//! M4 reference adapters for RESPONSES: httparse in response mode, and hyper's client-side
//! HTTP/1 connection (which parses the response head with httparse and then frames the body
//! itself: HEAD / 1xx / 204 / 304, Content-Length, chunked, close-delimited).
//!
//! UNVERIFIED TEST CODE.
//!
//! httparse 1.10.1 `Response::parse` with `ParserConfig::default()` (no obs-fold, no spaces
//! after names). hyper 1.12.0 `client::conn::http1::handshake` with defaults, on a
//! `tokio::io::duplex`: the server end reads the request head, writes the response octets and
//! closes its write side; the client sends one request with the given method.

use std::sync::{Arc, Mutex};
use std::time::Duration;

use http_body_util::{BodyExt, Empty};
use hyper::body::Bytes;
use hyper::Request;
use hyper_util::rt::TokioIo;
use tokio::io::{AsyncReadExt, AsyncWriteExt};

use crate::resp_model::RespHead;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefResp {
    /// A complete head: status, reason (as the reference reports it; httparse gives "" for a
    /// non-UTF-8 reason), fields (values OWS-trimmed), consumed octets.
    Complete { head: RespHead, consumed: usize },
    Incomplete,
    Reject(String),
}

impl RefResp {
    pub fn kind(&self) -> &'static str {
        match self {
            RefResp::Complete { .. } => "ACC",
            RefResp::Incomplete => "INC",
            RefResp::Reject(_) => "REJ",
        }
    }
}

/// httparse, response mode, up to 128 fields.
pub fn httparse_response(buf: &[u8]) -> RefResp {
    let mut headers = vec![httparse::EMPTY_HEADER; 128];
    let mut r = httparse::Response::new(&mut headers);
    match r.parse(buf) {
        Ok(httparse::Status::Complete(n)) => {
            let fields = r.headers.iter().map(|h| (h.name.as_bytes().to_vec(), crate::trim_ows(h.value).to_vec())).collect();
            let version_ok = r.version == Some(1);
            let mut reason = r.reason.unwrap_or("").as_bytes().to_vec();
            if !version_ok {
                // keep the information visible: an HTTP/1.0 response accepted by httparse
                reason.splice(0..0, b"[HTTP/1.0] ".iter().copied());
            }
            RefResp::Complete { head: RespHead { status: r.code.unwrap_or(0), reason, fields }, consumed: n }
        }
        Ok(httparse::Status::Partial) => RefResp::Incomplete,
        Err(e) => RefResp::Reject(format!("{:?}", e)),
    }
}

/// What hyper's client made of a response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HyperResp {
    /// The response head was accepted; `body`: Ok(content octets) or Err(error text).
    Accept { status: u16, fields: Vec<(Vec<u8>, Vec<u8>)>, body: Result<Vec<u8>, String> },
    Reject(String),
    /// The input ended before a complete head (hyper reports IncompleteMessage).
    Incomplete,
    Timeout,
}

impl HyperResp {
    pub fn kind(&self) -> &'static str {
        match self {
            HyperResp::Accept { body: Ok(_), .. } => "ACC",
            HyperResp::Accept { body: Err(_), .. } => "ACC/body-err",
            HyperResp::Reject(_) => "REJ",
            HyperResp::Incomplete => "INC",
            HyperResp::Timeout => "TIMEOUT",
        }
    }
}

pub struct HyperClient {
    rt: tokio::runtime::Runtime,
}

impl Default for HyperClient {
    fn default() -> Self {
        Self::new()
    }
}

impl HyperClient {
    pub fn new() -> Self {
        HyperClient { rt: tokio::runtime::Builder::new_current_thread().enable_time().build().expect("tokio runtime") }
    }

    /// Send one request with `method` and answer it with `response` (then end of stream).
    pub fn exchange(&self, method: &str, response: &[u8]) -> HyperResp {
        self.rt.block_on(hyper_exchange(method.to_string(), response.to_vec()))
    }
}

async fn hyper_exchange(method: String, response: Vec<u8>) -> HyperResp {
    let (cli, srv) = tokio::io::duplex(response.len() + 64 * 1024);
    let result: Arc<Mutex<Option<HyperResp>>> = Arc::new(Mutex::new(None));
    let res2 = result.clone();
    let server = async move {
        let (mut rd, mut wr) = tokio::io::split(srv);
        // read the request head
        let mut got = Vec::new();
        let mut b = [0u8; 1024];
        while !got.windows(4).any(|w| w == b"\r\n\r\n") {
            match rd.read(&mut b).await {
                Ok(0) | Err(_) => break,
                Ok(n) => got.extend_from_slice(&b[..n]),
            }
        }
        let _ = wr.write_all(&response).await;
        let _ = wr.shutdown().await;
        // keep the read side open until the client is done
        let mut sink = Vec::new();
        let _ = rd.read_to_end(&mut sink).await;
    };
    let client = async move {
        let (mut sender, conn) = match hyper::client::conn::http1::handshake::<_, Empty<Bytes>>(TokioIo::new(cli)).await {
            Ok(x) => x,
            Err(e) => {
                *res2.lock().unwrap() = Some(HyperResp::Reject(format!("handshake: {}", e)));
                return;
            }
        };
        let conn_task = async move {
            let _ = conn.await;
        };
        let res3 = res2.clone();
        let req_task = async move {
            let req = Request::builder().method(method.as_str()).uri("/").header("host", "a").body(Empty::<Bytes>::new()).expect("request");
            let r = match sender.send_request(req).await {
                Ok(resp) => {
                    let status = resp.status().as_u16();
                    let fields = resp.headers().iter().map(|(n, v)| (n.as_str().as_bytes().to_vec(), v.as_bytes().to_vec())).collect();
                    let body = match resp.into_body().collect().await {
                        Ok(c) => Ok(c.to_bytes().to_vec()),
                        Err(e) => Err(format!("{}", e)),
                    };
                    HyperResp::Accept { status, fields, body }
                }
                Err(e) if e.is_incomplete_message() => HyperResp::Incomplete,
                Err(e) => HyperResp::Reject(format!("{}", e)),
            };
            *res3.lock().unwrap() = Some(r);
            drop(sender);
        };
        tokio::join!(conn_task, req_task);
    };
    let _ = tokio::time::timeout(Duration::from_secs(3), async { tokio::join!(server, client) }).await;
    let r = result.lock().unwrap().take();
    r.unwrap_or(HyperResp::Timeout)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn references_basics() {
        assert!(matches!(httparse_response(b"HTTP/1.1 200 OK\r\nA: b\r\n\r\nxx"), RefResp::Complete { consumed: 25, .. }));
        assert_eq!(httparse_response(b"HTTP/1.1 200 OK\r\nA: b\r\n"), RefResp::Incomplete);
        let h = HyperClient::new();
        match h.exchange("GET", b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc") {
            HyperResp::Accept { status: 200, body: Ok(b), .. } => assert_eq!(b, b"abc"),
            o => panic!("{:?}", o),
        }
        match h.exchange("HEAD", b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\n") {
            HyperResp::Accept { status: 200, body: Ok(b), .. } => assert!(b.is_empty()),
            o => panic!("{:?}", o),
        }
        match h.exchange("GET", b"HTTP/1.1 200 OK\r\n\r\nuntil close") {
            HyperResp::Accept { status: 200, body: Ok(b), .. } => assert_eq!(b, b"until close"),
            o => panic!("{:?}", o),
        }
    }
}
