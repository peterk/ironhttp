//! M4 driver: the verified connection core (`ironhttp_core::conn::machine::Conn`) driven by a
//! test shell that obeys the shell obligations of TCB.md:
//!
//! * S-2:  unconsumed octets of a side are presented again, in order, in front of newer ones;
//! * S-10: client octets are offered only while `want_client_read`; when it turns true and
//!         client octets are buffered, they are offered at once;
//! * S-11: upstream octets (and the upstream end) are delivered before any further client octets;
//! * S-14: after a step that consumed octets and did not close, `step` is called again with the
//!         rest (same event) until a call consumes 0 or closes;
//! * S-15: an end of stream is reported only after every octet of that side was offered;
//! * S-9:  after `close` nothing more is offered (the harness makes one probing step, which must
//!         consume and write nothing and answer close).
//!
//! UNVERIFIED TEST CODE. The harness also checks, after every step, what the contract promises
//! and the shell can observe: consumed <= input, the output bounds (ii), `want_client_read`
//! (v) as far as it is observable, nothing written toward the upstream on non-client events.

use ironhttp_core::conn::machine::Conn;
use ironhttp_core::spec::conn_contract::{ConnConfig, ConnEvent, ConnectionCore};
use ironhttp_core::spec::proxy_contract::ProxyConfig;

use crate::model::{ModelBodyLimits, ModelLimits};
use crate::request::{core_body_limits, core_limits};

pub const PSEUDONYM: &[u8] = b"ironhttp";

#[derive(Clone, Copy, Debug)]
pub struct ConnLimits {
    pub req_head: ModelLimits,
    pub req_body: ModelBodyLimits,
    pub resp_head: ModelLimits,
    pub resp_body: ModelBodyLimits,
    pub max_interim: usize,
}

pub const TEST_CONN: ConnLimits = ConnLimits {
    req_head: crate::ironhttp::TEST_LIMITS,
    req_body: crate::request::TEST_BODY_LIMITS,
    resp_head: crate::ironhttp::TEST_LIMITS,
    resp_body: crate::request::TEST_BODY_LIMITS,
    max_interim: 3,
};

/// Small limits so that short generated inputs hit every limit path.
pub const TINY_CONN: ConnLimits = ConnLimits {
    req_head: crate::ironhttp::TINY_LIMITS,
    req_body: crate::request::TINY_BODY_LIMITS,
    resp_head: ModelLimits { max_head_len: 120, max_fields: 3, max_line_len: 48 },
    resp_body: crate::request::TINY_BODY_LIMITS,
    max_interim: 1,
};

pub fn conn_config(l: &ConnLimits, pseudonym: &[u8]) -> ConnConfig {
    ConnConfig {
        proxy: ProxyConfig { via_pseudonym: pseudonym.to_vec(), head_limits: core_limits(&l.req_head), body_limits: core_body_limits(&l.req_body) },
        resp_head_limits: core_limits(&l.resp_head),
        resp_body_limits: core_body_limits(&l.resp_body),
        max_interim: l.max_interim,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ev {
    C,
    U,
    CE,
    UE,
}

impl Ev {
    fn core(self) -> ConnEvent {
        match self {
            Ev::C => ConnEvent::ClientData,
            Ev::U => ConnEvent::UpstreamData,
            Ev::CE => ConnEvent::ClientEof,
            Ev::UE => ConnEvent::UpstreamEof,
        }
    }
}

#[derive(Clone, Debug)]
pub struct StepRec {
    pub ev: Ev,
    pub input_len: usize,
    pub consumed: usize,
    pub up_written: usize,
    pub cl_written: usize,
    pub close: bool,
    pub want: bool,
}

pub struct Harness {
    conn: Conn,
    p: usize,
    /// Everything written toward the upstream / the client.
    pub uo: Vec<u8>,
    pub co: Vec<u8>,
    /// Octets consumed from the client / the upstream.
    pub ci: usize,
    pub ui: usize,
    /// Buffered, not yet consumed.
    pub cbuf: Vec<u8>,
    pub ubuf: Vec<u8>,
    /// The buffered octets were offered and the last step on them consumed nothing.
    c_stalled: bool,
    u_stalled: bool,
    pending_ceof: bool,
    pending_ueof: bool,
    pub ceof_sent: bool,
    pub ueof_sent: bool,
    pub closed: bool,
    pub want: bool,
    pub log: Vec<StepRec>,
    pub violations: Vec<String>,
}

impl Harness {
    pub fn new(l: &ConnLimits) -> Self {
        let cfg = conn_config(l, PSEUDONYM);
        Harness {
            conn: Conn::new(&cfg),
            p: PSEUDONYM.len(),
            uo: Vec::new(),
            co: Vec::new(),
            ci: 0,
            ui: 0,
            cbuf: Vec::new(),
            ubuf: Vec::new(),
            c_stalled: false,
            u_stalled: false,
            pending_ceof: false,
            pending_ueof: false,
            ceof_sent: false,
            ueof_sent: false,
            closed: false,
            want: true,
            log: Vec::new(),
            violations: Vec::new(),
        }
    }

    /// One raw `step` with the checks that hold for every call.
    fn raw(&mut self, ev: Ev) -> StepRec {
        let input: Vec<u8> = match ev {
            Ev::C => self.cbuf.clone(),
            Ev::U => self.ubuf.clone(),
            _ => Vec::new(),
        };
        let (u0, c0) = (self.uo.len(), self.co.len());
        let was_closed = self.closed;
        let r = self.conn.step(ev.core(), &input, &mut self.uo, &mut self.co);
        let rec = StepRec { ev, input_len: input.len(), consumed: r.consumed, up_written: self.uo.len() - u0, cl_written: self.co.len() - c0, close: r.close, want: r.want_client_read };
        if r.consumed > input.len() {
            self.violations.push(format!("{:?}: consumed {} > input {}", ev, r.consumed, input.len()));
        }
        if matches!(ev, Ev::CE | Ev::UE) && r.consumed != 0 {
            self.violations.push(format!("{:?} consumed {}", ev, r.consumed));
        }
        if ev != Ev::C && rec.up_written != 0 {
            self.violations.push(format!("{:?} wrote {} octets upstream", ev, rec.up_written));
        }
        if was_closed && (!r.close || r.consumed != 0 || rec.up_written != 0 || rec.cl_written != 0) {
            self.violations.push(format!("step after close did something: {:?}", rec));
        }
        if ev == Ev::UE && !r.close {
            self.violations.push("UpstreamEof did not close".into());
        }
        if r.want_client_read && r.close {
            self.violations.push("want_client_read with close".into());
        }
        let consumed = r.consumed.min(input.len());
        match ev {
            Ev::C => {
                self.ci += consumed;
                self.cbuf.drain(..consumed);
            }
            Ev::U => {
                self.ui += consumed;
                self.ubuf.drain(..consumed);
            }
            Ev::CE => self.ceof_sent = true,
            Ev::UE => self.ueof_sent = true,
        }
        if (self.ceof_sent || self.closed) && r.want_client_read {
            self.violations.push("want_client_read after client end / close".into());
        }
        // (ii) output bounds
        let p = self.p;
        if self.uo.len() > (8 + p) * self.ci {
            self.violations.push(format!("uo {} > (8+p) ci = {}", self.uo.len(), (8 + p) * self.ci));
        }
        if self.co.len() > (8 + p) * self.ui + 73 {
            self.violations.push(format!("co {} > (8+p) ui + 73 = {}", self.co.len(), (8 + p) * self.ui + 73));
        }
        self.closed = r.close;
        // S-10: when want_client_read turns true, buffered client octets are offered again.
        if r.want_client_read && !self.want {
            self.c_stalled = false;
        }
        self.want = r.want_client_read;
        self.log.push(rec.clone());
        rec
    }

    /// S-14: re-call on one side until it consumes nothing or closes.
    fn drain(&mut self, ev: Ev) {
        loop {
            let r = self.raw(ev);
            if r.close {
                return;
            }
            if r.consumed == 0 {
                match ev {
                    Ev::C => self.c_stalled = true,
                    _ => self.u_stalled = true,
                }
                return;
            }
            if self.log.len() > 1_000_000 {
                self.violations.push("more than 10^6 steps".into());
                self.closed = true;
                return;
            }
        }
    }

    /// Deliver everything that may be delivered now, in the S-11 order.
    pub fn pump(&mut self) {
        loop {
            if self.closed {
                return;
            }
            if !self.ubuf.is_empty() && !self.u_stalled {
                self.drain(Ev::U);
                continue;
            }
            if self.pending_ueof && (self.ubuf.is_empty() || self.u_stalled) {
                self.pending_ueof = false;
                self.raw(Ev::UE);
                continue;
            }
            if self.want && !self.cbuf.is_empty() && !self.c_stalled {
                self.drain(Ev::C);
                continue;
            }
            if self.pending_ceof && (self.cbuf.is_empty() || self.c_stalled) {
                self.pending_ceof = false;
                self.raw(Ev::CE);
                continue;
            }
            return;
        }
    }

    pub fn client(&mut self, bytes: &[u8]) {
        if bytes.is_empty() {
            return;
        }
        assert!(!self.pending_ceof && !self.ceof_sent, "client octets after the client end");
        self.cbuf.extend_from_slice(bytes);
        self.c_stalled = false;
        self.pump();
    }

    pub fn upstream(&mut self, bytes: &[u8]) {
        if bytes.is_empty() {
            return;
        }
        self.ubuf.extend_from_slice(bytes);
        self.u_stalled = false;
        self.pump();
    }

    pub fn client_eof(&mut self) {
        if !self.ceof_sent {
            self.pending_ceof = true;
        }
        self.pump();
    }

    pub fn upstream_eof(&mut self) {
        if !self.ueof_sent {
            self.pending_ueof = true;
        }
        self.pump();
    }

    /// The probing step after close (S-9 says the shell never calls again; the core must ignore
    /// it anyway).
    pub fn probe_after_close(&mut self) {
        if self.closed {
            let mut c = self.cbuf.clone();
            c.extend_from_slice(b"GET / HTTP/1.1\r\nHost: a\r\n\r\n");
            self.cbuf = c;
            self.raw(Ev::C);
            self.ubuf.extend_from_slice(b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n");
            self.raw(Ev::U);
            self.raw(Ev::UE);
        }
    }

    /// Raw access for the fuzz target: one step of any event with explicit input (not S-10/S-14
    /// compliant). Returns the step record.
    pub fn step_raw(&mut self, ev: Ev, add: &[u8]) -> StepRec {
        match ev {
            Ev::C => self.cbuf.extend_from_slice(add),
            Ev::U => self.ubuf.extend_from_slice(add),
            _ => {}
        }
        self.raw(ev)
    }
}
