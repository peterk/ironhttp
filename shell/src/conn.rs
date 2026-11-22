//! One client connection: the byte pump around the verified `Conn` (TCB.md S-1 .. S-17).
//!
//! Every decision about HTTP octets is the core's. This module only
//!   - reads octets from the two sockets into the two side buffers (`cbuf`, `ubuf`),
//!   - offers them to `Conn::step` (upstream first, S-11; drained until a step consumes 0, S-14;
//!     end of stream only after the buffered octets of that side were offered, S-15),
//!   - writes exactly what `step` appended to `out_up` / `out_cl` (S-2), nothing else (S-17),
//!   - opens one upstream connection lazily, never reused or shared (S-1),
//!   - closes on the core's `close` with a lingering close of the client (S-9), and on timeouts
//!     (S-7) or I/O errors without writing anything.
//! Comments of the form `S-n` mark where an obligation is implemented (docs/M5_SHELL_NOTES.md).

use std::io;
use std::net::SocketAddr;
use std::sync::Arc;
use std::time::Duration;

use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::tcp::{OwnedReadHalf, OwnedWriteHalf};
use tokio::net::TcpStream;
use tokio::sync::watch;
use tokio::time::{sleep_until, timeout, Instant};
use tracing::{debug, info, warn};

use ironhttp_core::conn::machine::Conn;
use ironhttp_core::spec::conn_contract::{ConnEvent, ConnStep, ConnectionCore};

use crate::config::{Config, Route, LINGER_MAX_OCTETS};

/// Stop reading the upstream (and the client) while this many octets wait for the client, and
/// stop reading the client while this many wait for the upstream (bounded memory).
const OUT_HIGH_WATER: usize = 256 * 1024;
/// Size of one socket read.
const READ_CHUNK: usize = 16 * 1024;

/// Where the connection is in the request / answer cycle, as far as the shell can observe it
/// (used only to choose a timeout; closing is always permitted).
#[derive(Clone, Copy, Debug)]
enum Phase {
    /// Waiting for (the rest of) a request head. `first`: the first request of the connection.
    AwaitHead { start: Instant, first_octet: Option<Instant>, first: bool },
    /// A head has been forwarded; the answer is not complete yet.
    Exchange { start: Instant },
}

/// Why the connection ended (for the log).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CloseReason {
    Core,
    Timeout,
    ClientIoError,
    UpstreamIoError,
    Shutdown,
}

/// What the event loop observed; produced by `select!` without holding borrows.
enum Io {
    ClientWrote(io::Result<usize>),
    UpstreamWrote(io::Result<usize>),
    UpstreamRead(io::Result<usize>),
    ClientRead(io::Result<usize>),
    Deadline,
    Shutdown,
}

/// The core and the buffers; no sockets.
struct Pump {
    core: Conn,
    /// Unconsumed client octets, in order (S-2).
    cbuf: Vec<u8>,
    /// Unconsumed upstream octets, in order (S-2).
    ubuf: Vec<u8>,
    /// Octets the core appended for the upstream / the client and not yet written (S-2).
    out_up: Vec<u8>,
    out_cl: Vec<u8>,
    want_client_read: bool,
    closed: bool,
    c_eof_seen: bool,
    c_eof_reported: bool,
    u_eof_seen: bool,
    u_eof_reported: bool,
    /// The last step on that side's (unchanged) buffered octets consumed nothing.
    c_last_zero: bool,
    u_last_zero: bool,
    phase: Phase,
    steps: u64,
}

/// Result of a non-blocking upstream read.
enum TryUp {
    Nothing,
    Got,
    Err(io::Error),
}

impl Pump {
    /// One `step` (S-2: `input` is exactly the unconsumed octets of that side; the consumed prefix
    /// is dropped, the rest kept in front of newer octets).
    fn step(&mut self, ev: ConnEvent) -> ConnStep {
        let up_before = self.out_up.len();
        let was_wanting = self.want_client_read;
        let empty: [u8; 0] = [];
        let input: &[u8] = match ev {
            ConnEvent::ClientData => &self.cbuf,
            ConnEvent::UpstreamData => &self.ubuf,
            ConnEvent::ClientEof | ConnEvent::UpstreamEof => &empty,
        };
        let r = self.core.step(ev, input, &mut self.out_up, &mut self.out_cl);
        self.steps += 1;
        match ev {
            ConnEvent::ClientData => {
                self.cbuf.drain(..r.consumed);
            }
            ConnEvent::UpstreamData => {
                self.ubuf.drain(..r.consumed);
            }
            _ => {}
        }
        self.want_client_read = r.want_client_read;
        if r.close {
            self.closed = true;
        }
        let now = Instant::now();
        if ev == ConnEvent::ClientData && self.out_up.len() > up_before {
            if let Phase::AwaitHead { .. } = self.phase {
                self.phase = Phase::Exchange { start: now };
            }
        }
        if !was_wanting && self.want_client_read {
            // The answer is complete and the connection stays open: keep-alive.
            self.phase = Phase::AwaitHead { start: now, first_octet: if self.cbuf.is_empty() { None } else { Some(now) }, first: false };
        }
        r
    }

    /// Offer everything that can be offered, in the order the obligations require. Returns an
    /// upstream read error seen by the non-blocking read (the caller closes).
    ///  1. buffered upstream octets, re-offered until a step consumes 0 (S-11, S-14);
    ///  2. the upstream end of stream, only once the upstream buffer is drained (S-15);
    ///  3. buffered client octets, only while `want_client_read` (S-10), and only after a
    ///     non-blocking read of the upstream found nothing new (S-11);
    ///  4. the client end of stream, once, after the client buffer was offered (S-10, S-15).
    fn process(&mut self, up_r: Option<&OwnedReadHalf>, ucap: usize, client_allowed: bool) -> Option<io::Error> {
        loop {
            if self.closed {
                return None;
            }
            if !self.ubuf.is_empty() && !self.u_last_zero {
                let r = self.step(ConnEvent::UpstreamData);
                self.u_last_zero = r.consumed == 0;
                if r.consumed > 0 {
                    self.c_last_zero = false;
                }
                continue;
            }
            if self.u_eof_seen && !self.u_eof_reported && (self.ubuf.is_empty() || self.u_last_zero) {
                self.u_eof_reported = true;
                self.step(ConnEvent::UpstreamEof);
                continue;
            }
            if !client_allowed {
                return None;
            }
            if self.want_client_read && !self.c_eof_reported && !self.cbuf.is_empty() && !self.c_last_zero {
                // S-11: upstream octets that have already arrived go first.
                match self.try_read_upstream(up_r, ucap) {
                    TryUp::Got => continue,
                    TryUp::Err(e) => return Some(e),
                    TryUp::Nothing => {}
                }
                let r = self.step(ConnEvent::ClientData);
                self.c_last_zero = r.consumed == 0;
                if r.consumed > 0 {
                    self.u_last_zero = false;
                }
                continue;
            }
            if self.c_eof_seen
                && !self.c_eof_reported
                && (self.cbuf.is_empty() || (self.c_last_zero && self.want_client_read))
            {
                self.c_eof_reported = true;
                self.step(ConnEvent::ClientEof);
                self.u_last_zero = false;
                continue;
            }
            return None;
        }
    }

    fn try_read_upstream(&mut self, up_r: Option<&OwnedReadHalf>, ucap: usize) -> TryUp {
        let Some(r) = up_r else { return TryUp::Nothing };
        if self.u_eof_seen || self.ubuf.len() >= ucap {
            return TryUp::Nothing;
        }
        let mut tmp = [0u8; READ_CHUNK];
        let room = (ucap - self.ubuf.len()).min(READ_CHUNK);
        match r.try_read(&mut tmp[..room]) {
            Ok(0) => {
                self.u_eof_seen = true;
                TryUp::Got
            }
            Ok(n) => {
                self.ubuf.extend_from_slice(&tmp[..n]);
                self.u_last_zero = false;
                TryUp::Got
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => TryUp::Nothing,
            Err(e) => TryUp::Err(e),
        }
    }

    /// No request in progress and nothing buffered or pending: a safe point for a graceful stop.
    fn idle_point(&self) -> bool {
        matches!(self.phase, Phase::AwaitHead { first_octet: None, .. })
            && self.cbuf.is_empty()
            && self.ubuf.is_empty()
            && self.out_cl.is_empty()
            && self.out_up.is_empty()
    }
}

async fn read_opt(r: Option<&mut OwnedReadHalf>, buf: &mut [u8]) -> io::Result<usize> {
    match r {
        Some(r) => r.read(buf).await,
        None => std::future::pending().await,
    }
}

async fn write_opt(w: Option<&mut OwnedWriteHalf>, buf: &[u8]) -> io::Result<usize> {
    match w {
        Some(w) => w.write(buf).await,
        None => std::future::pending().await,
    }
}

/// Connect to the pinned upstream addresses in order, within the connect timeout.
async fn connect_upstream(route: &Route, t: Duration) -> io::Result<TcpStream> {
    let mut last = io::Error::new(io::ErrorKind::NotFound, "no upstream address");
    for a in &route.upstream_addrs {
        match timeout(t, TcpStream::connect(a)).await {
            Ok(Ok(s)) => {
                let _ = s.set_nodelay(true);
                return Ok(s);
            }
            Ok(Err(e)) => last = e,
            Err(_) => last = io::Error::new(io::ErrorKind::TimedOut, "upstream connect timed out"),
        }
    }
    Err(last)
}

/// S-9 lingering close of the client: shut down our write side, then read and discard (never
/// offered to `step`) until the client closes, `linger` passed or `LINGER_MAX_OCTETS` were read.
async fn linger_close(mut w: OwnedWriteHalf, mut r: OwnedReadHalf, linger: Duration, client_ended: bool) {
    let _ = timeout(linger, w.shutdown()).await;
    if client_ended {
        return;
    }
    let deadline = Instant::now() + linger;
    let mut buf = [0u8; READ_CHUNK];
    let mut total = 0usize;
    loop {
        match tokio::time::timeout_at(deadline, r.read(&mut buf)).await {
            Ok(Ok(0)) | Ok(Err(_)) | Err(_) => break,
            Ok(Ok(n)) => {
                total += n;
                if total >= LINGER_MAX_OCTETS {
                    break;
                }
            }
        }
    }
}

/// Serve one client connection until it closes.
pub async fn serve(client: TcpStream, peer: SocketAddr, route: Arc<Route>, cfg: Arc<Config>, mut shutdown: watch::Receiver<bool>, id: u64) {
    let started = Instant::now();
    let _ = client.set_nodelay(true);
    let t = cfg.timeouts;
    let ccap = cfg.client_buf_cap();
    let ucap = cfg.upstream_buf_cap();
    // `conn_config_wf` holds: `Config` exists only after `validate` called `conn_config_ok` (S-8).
    let core = Conn::new(&cfg.conn_config());
    let (mut cl_r, mut cl_w) = client.into_split();
    let mut up: Option<(OwnedReadHalf, OwnedWriteHalf)> = None;
    let mut up_connect_tried = false;
    let mut up_write_broken = false;
    let mut shutdown_seen = *shutdown.borrow();
    let mut p = Pump {
        core,
        cbuf: Vec::with_capacity(READ_CHUNK),
        ubuf: Vec::new(),
        out_up: Vec::new(),
        out_cl: Vec::new(),
        want_client_read: true,
        closed: false,
        c_eof_seen: false,
        c_eof_reported: false,
        u_eof_seen: false,
        u_eof_reported: false,
        c_last_zero: false,
        u_last_zero: false,
        phase: Phase::AwaitHead { start: started, first_octet: None, first: true },
        steps: 0,
    };
    let (mut c_in, mut c_out, mut u_in, mut u_out) = (0u64, 0u64, 0u64, 0u64);
    let mut last_progress = Instant::now();
    let mut ctmp = vec![0u8; READ_CHUNK];
    let mut utmp = vec![0u8; READ_CHUNK];
    info!(conn = id, %peer, upstream = %route.upstream_name, "accepted");

    let reason = loop {
        let client_allowed = p.out_cl.len() < OUT_HIGH_WATER;
        if let Some(e) = p.process(up.as_ref().map(|(r, _)| r), ucap, client_allowed) {
            debug!(conn = id, error = %e, "upstream read error");
            break CloseReason::UpstreamIoError;
        }
        // S-1: exactly one upstream connection, opened when the core first has octets for it,
        // never pooled; a failed connect is an upstream stream that ended before any octet, so
        // the core answers 502 if a request is outstanding (no shell-written octets, S-17).
        if !p.closed && !p.out_up.is_empty() && up.is_none() && !up_connect_tried {
            up_connect_tried = true;
            match connect_upstream(&route, t.connect).await {
                Ok(s) => {
                    debug!(conn = id, "upstream connected");
                    up = Some(s.into_split());
                }
                Err(e) => {
                    warn!(conn = id, upstream = %route.upstream_name, error = %e, "upstream connect failed");
                    p.u_eof_seen = true;
                    up_write_broken = true;
                }
            }
            last_progress = Instant::now();
            continue;
        }
        if up_write_broken {
            // Nothing can be delivered any more; the upstream side is ending.
            p.out_up.clear();
        }
        if p.closed {
            break CloseReason::Core;
        }
        if shutdown_seen && p.idle_point() {
            break CloseReason::Shutdown;
        }

        // S-7 timeouts.
        let now = Instant::now();
        let mut deadline = match p.phase {
            Phase::AwaitHead { start, first_octet: None, first } => start + if first { t.header } else { t.idle },
            Phase::AwaitHead { first_octet: Some(f), .. } => f + t.header,
            Phase::Exchange { start } => (start + t.exchange).min(last_progress + t.io),
        };
        if !p.out_cl.is_empty() || !p.out_up.is_empty() {
            deadline = deadline.min(last_progress + t.io);
        }
        if deadline <= now {
            break CloseReason::Timeout;
        }

        let up_open = up.is_some();
        let can_read_up = up_open && !p.u_eof_seen && p.ubuf.len() < ucap && p.out_cl.len() < OUT_HIGH_WATER;
        // S-10: read the client only while the core wants it; S-11: and only when no upstream
        // octets wait to be offered and the upstream is not back-pressured.
        let can_read_cl = p.want_client_read
            && !p.c_eof_seen
            && p.cbuf.len() < ccap
            && p.out_up.len() < OUT_HIGH_WATER
            && p.out_cl.len() < OUT_HIGH_WATER
            && (p.ubuf.is_empty() || p.u_last_zero);
        let uroom = (ucap.saturating_sub(p.ubuf.len())).min(READ_CHUNK);
        let croom = (ccap.saturating_sub(p.cbuf.len())).min(READ_CHUNK);
        let (up_r, up_w) = match up.as_mut() {
            Some((r, w)) => (Some(r), Some(w)),
            None => (None, None),
        };
        let ev = tokio::select! {
            biased;
            r = write_opt(Some(&mut cl_w), &p.out_cl), if !p.out_cl.is_empty() => Io::ClientWrote(r),
            r = write_opt(up_w, &p.out_up), if up_open && !up_write_broken && !p.out_up.is_empty() => Io::UpstreamWrote(r),
            r = read_opt(up_r, &mut utmp[..uroom]), if can_read_up => Io::UpstreamRead(r),
            r = cl_r.read(&mut ctmp[..croom]), if can_read_cl => Io::ClientRead(r),
            _ = sleep_until(deadline) => Io::Deadline,
            _ = shutdown.changed(), if !shutdown_seen => Io::Shutdown,
        };
        match ev {
            Io::ClientWrote(Ok(n)) => {
                p.out_cl.drain(..n);
                c_out += n as u64;
                last_progress = Instant::now();
            }
            Io::ClientWrote(Err(e)) => {
                debug!(conn = id, error = %e, "client write error");
                break CloseReason::ClientIoError;
            }
            Io::UpstreamWrote(Ok(n)) => {
                p.out_up.drain(..n);
                u_out += n as u64;
                last_progress = Instant::now();
            }
            Io::UpstreamWrote(Err(e)) => {
                // The upstream stopped reading (it may still be sending an early answer): stop
                // writing, keep reading it, and let its end of stream reach the core.
                debug!(conn = id, error = %e, "upstream write error");
                up_write_broken = true;
                p.out_up.clear();
                last_progress = Instant::now();
            }
            Io::UpstreamRead(Ok(0)) => {
                p.u_eof_seen = true;
                last_progress = Instant::now();
            }
            Io::UpstreamRead(Ok(n)) => {
                p.ubuf.extend_from_slice(&utmp[..n]);
                p.u_last_zero = false;
                u_in += n as u64;
                last_progress = Instant::now();
            }
            Io::UpstreamRead(Err(e)) => {
                // Not a clean end of stream: never reported as UpstreamEof (S-12/S-15 spirit:
                // a reset must not complete a close-delimited answer).
                debug!(conn = id, error = %e, "upstream read error");
                break CloseReason::UpstreamIoError;
            }
            Io::ClientRead(Ok(0)) => {
                p.c_eof_seen = true;
                last_progress = Instant::now();
            }
            Io::ClientRead(Ok(n)) => {
                p.cbuf.extend_from_slice(&ctmp[..n]);
                p.c_last_zero = false;
                c_in += n as u64;
                let now = Instant::now();
                if let Phase::AwaitHead { first_octet: ref mut f @ None, .. } = p.phase {
                    *f = Some(now);
                }
                last_progress = now;
            }
            Io::ClientRead(Err(e)) => {
                debug!(conn = id, error = %e, "client read error");
                break CloseReason::ClientIoError;
            }
            Io::Deadline => {}
            Io::Shutdown => shutdown_seen = true,
        }
    };

    // Closing. Nothing more is offered to the core (S-3, S-9); unconsumed octets are dropped.
    match reason {
        CloseReason::Core | CloseReason::UpstreamIoError => {
            // S-9: write out everything the core appended, then close both connections.
            if let Some((_, w)) = up.as_mut() {
                if !up_write_broken && !p.out_up.is_empty() {
                    if timeout(t.io, w.write_all(&p.out_up)).await.is_ok() {
                        u_out += p.out_up.len() as u64;
                    }
                }
            }
            drop(up.take()); // never reused (S-1)
            if !p.out_cl.is_empty() && matches!(timeout(t.io, cl_w.write_all(&p.out_cl)).await, Ok(Ok(()))) {
                c_out += p.out_cl.len() as u64;
            }
            linger_close(cl_w, cl_r, t.linger, p.c_eof_seen).await;
        }
        CloseReason::Timeout | CloseReason::Shutdown => {
            // S-17: no octets of our own; S-9 lingering close.
            drop(up.take());
            linger_close(cl_w, cl_r, t.linger, p.c_eof_seen).await;
        }
        CloseReason::ClientIoError => {
            drop(up.take());
        }
    }
    info!(
        conn = id,
        reason = ?reason,
        client_in = c_in,
        client_out = c_out,
        upstream_in = u_in,
        upstream_out = u_out,
        steps = p.steps,
        ms = started.elapsed().as_millis() as u64,
        "closed"
    );
}
