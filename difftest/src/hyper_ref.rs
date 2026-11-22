//! Reference adapter: hyper's HTTP/1 server-side connection, driven on an in-memory duplex
//! stream (no sockets).
//!
//! The whole input is written to the client end and the write side is then closed. A service
//! records the head of every request hyper hands to it (method, target, header map), drains
//! the request body and answers 200 (400 if the body failed to decode). The verdict is about
//! the *first* request:
//!
//! * the service was called                         -> `Accept` (with what hyper reported)
//! * hyper failed with a parse error / wrote 4xx    -> `Reject`
//! * hyper hit end of input before a complete head  -> `Incomplete`
//!
//! The note records how many requests hyper found in the buffer and the response statuses,
//! which shows how hyper *framed* the input (body length, pipelining): useful from M2 on.
//!
//! Faithfulness notes: hyper reports field names lower-cased and the target as a parsed
//! `http::Uri` printed back; it validates framing headers while parsing the head, so a
//! `Reject` may be about Content-Length / Transfer-Encoding rather than head syntax.

use std::convert::Infallible;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use http_body_util::{BodyExt, Full};
use hyper::body::{Bytes, Incoming};
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper::{Request, Response};
use hyper_util::rt::TokioIo;
use tokio::io::{AsyncReadExt, AsyncWriteExt};

use crate::{response_statuses, HeadParser, Observation, Verdict};

pub struct HyperRef {
    rt: tokio::runtime::Runtime,
}

impl HyperRef {
    pub fn new() -> Self {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .build()
            .expect("tokio current-thread runtime");
        HyperRef { rt }
    }
}

impl Default for HyperRef {
    fn default() -> Self {
        Self::new()
    }
}

type Seen = (Vec<u8>, Vec<u8>, Vec<(Vec<u8>, Vec<u8>)>);

/// What hyper made of the body of one request: `Ok((content octets, trailer fields))`, or
/// `Err(incomplete)` - `true` when the input ended inside the body.
pub type BodySeen = Option<Result<(usize, usize), bool>>;

async fn drive(buf: Vec<u8>) -> Observation {
    drive_full(buf).await.0
}

/// The observation plus, per request hyper handed to the service, what became of its body.
async fn drive_full(buf: Vec<u8>) -> (Observation, Vec<BodySeen>) {
    let seen: Arc<Mutex<Vec<Seen>>> = Arc::new(Mutex::new(Vec::new()));
    let bodies: Arc<Mutex<Vec<BodySeen>>> = Arc::new(Mutex::new(Vec::new()));
    let seen_svc = seen.clone();
    let bodies_svc = bodies.clone();
    let service = service_fn(move |req: Request<Incoming>| {
        // Record synchronously, at the moment hyper has accepted the head.
        seen_svc.lock().unwrap().push((
            req.method().as_str().as_bytes().to_vec(),
            req.uri().to_string().into_bytes(),
            req.headers()
                .iter()
                .map(|(n, v)| (n.as_str().as_bytes().to_vec(), v.as_bytes().to_vec()))
                .collect(),
        ));
        let idx = {
            let mut b = bodies_svc.lock().unwrap();
            b.push(None);
            b.len() - 1
        };
        let bodies_svc = bodies_svc.clone();
        async move {
            let collected = req.into_body().collect().await;
            let body_ok = collected.is_ok();
            bodies_svc.lock().unwrap()[idx] = Some(match collected {
                Ok(c) => {
                    let trailers = c.trailers().map_or(0, |t| t.len());
                    Ok((c.to_bytes().len(), trailers))
                }
                // EOF inside the body is reported as a body/IO error, not IncompleteMessage.
                Err(e) => Err(e.is_incomplete_message() || { let d = format!("{:?}", e); d.contains("UnexpectedEof") || d.contains("IncompleteBody") || d.contains("end of file") }),
            });
            let status = if body_ok { 200 } else { 400 };
            Ok::<_, Infallible>(
                Response::builder().status(status).body(Full::new(Bytes::from_static(b"ok\n"))).unwrap(),
            )
        }
    });

    let (client, server) = tokio::io::duplex(buf.len() + 64 * 1024);
    let (mut rd, mut wr) = tokio::io::split(client);
    let conn = async move {
        // Defaults everywhere (they are the reference), except: half_close so that requests
        // already in the buffer are still served after the client closed its write side, and
        // no header-read timer (there is no clock in this test).
        let res = http1::Builder::new()
            .half_close(true)
            .header_read_timeout(None::<Duration>)
            .serve_connection(TokioIo::new(server), service)
            .await;
        res.err()
    };
    let writer = async move {
        let _ = wr.write_all(&buf).await;
        let _ = wr.shutdown().await;
    };
    let reader = async move {
        let mut out = Vec::new();
        let _ = rd.read_to_end(&mut out).await;
        out
    };
    let joined = async { tokio::join!(conn, writer, reader) };
    let outcome = tokio::time::timeout(Duration::from_secs(10), joined).await;

    let seen = seen.lock().unwrap().clone();
    let (err, statuses, timed_out) = match outcome {
        Ok((err, (), out)) => (err, response_statuses(&out), false),
        Err(_) => (None, Vec::new(), true),
    };
    let mut note = format!("{} req", seen.len());
    if !statuses.is_empty() {
        note.push_str(&format!(" -> {}", statuses.iter().map(u16::to_string).collect::<Vec<_>>().join(",")));
    }
    if let Some(e) = &err {
        note.push_str(&format!(" err: {}", e));
    }
    if timed_out {
        note.push_str(" TIMEOUT");
    }
    let verdict = match seen.into_iter().next() {
        Some((method, target, headers)) => Verdict::Accept { method, target, headers },
        None => match &err {
            Some(e) if e.is_incomplete_message() => Verdict::Incomplete,
            Some(_) => Verdict::Reject,
            // Clean end of input before any complete head (e.g. an empty buffer).
            None => Verdict::Incomplete,
        },
    };
    let bodies = bodies.lock().unwrap().clone();
    (Observation { verdict, note }, bodies)
}

impl HyperRef {
    /// Whole-request view (M2): the first request and how many requests hyper served.
    pub fn observe_request(&self, buf: &[u8]) -> crate::reqdiff::RefObservation {
        use crate::reqdiff::{RefObservation, RefVerdict};
        let (obs, bodies) = self.rt.block_on(drive_full(buf.to_vec()));
        let first = match (&obs.verdict, bodies.first()) {
            (Verdict::Accept { .. }, Some(Some(Ok((len, _))))) => RefVerdict::Accept { body_len: Some(*len) },
            (Verdict::Accept { .. }, Some(Some(Err(true)))) => RefVerdict::Incomplete,
            (Verdict::Accept { .. }, Some(Some(Err(false)))) => RefVerdict::Reject,
            // Head accepted, body never polled to the end (connection ended / timed out).
            (Verdict::Accept { .. }, _) => RefVerdict::Incomplete,
            (Verdict::Reject, _) => RefVerdict::Reject,
            _ => RefVerdict::Incomplete,
        };
        let requests = bodies.iter().filter(|b| matches!(b, Some(Ok(_)))).count();
        let lens: Vec<String> = bodies
            .iter()
            .map(|b| match b {
                Some(Ok((l, 0))) => format!("{}", l),
                Some(Ok((l, t))) => format!("{}+{}t", l, t),
                Some(Err(true)) => "inc".into(),
                Some(Err(false)) => "err".into(),
                None => "?".into(),
            })
            .collect();
        let note = format!("hyper: {} [bodies {}]", obs.note, lens.join(","));
        RefObservation { first, requests, note }
    }
}

impl HyperRef {
    /// M3 (P2): per request hyper handed to the service, what became of its body
    /// (`Some(Ok((content octets, trailers)))`, `Some(Err(incomplete))`, `None` never finished),
    /// plus the response statuses note.
    pub fn observe_bodies(&self, buf: &[u8]) -> (Vec<BodySeen>, String) {
        let (obs, bodies) = self.rt.block_on(drive_full(buf.to_vec()));
        (bodies, obs.note)
    }
}

impl HeadParser for HyperRef {
    fn name(&self) -> &'static str {
        "hyper"
    }

    fn parse(&self, buf: &[u8]) -> Verdict {
        self.observe(buf).verdict
    }

    fn observe(&self, buf: &[u8]) -> Observation {
        self.rt.block_on(drive(buf.to_vec()))
    }
}
