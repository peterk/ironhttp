//! Reference adapter: the `httparse` crate (the request parser underneath hyper).
//!
//! Configured as strictly as its API allows: a default `ParserConfig` (every `allow_*` /
//! `ignore_*` leniency switch off). Known remaining leniencies are listed in docs/TESTING.md.
//!
//! Faithfulness notes:
//! * httparse accepts HTTP/1.0 as well as HTTP/1.1 and reports the minor version; the
//!   [`Verdict`] has no version, so such heads are reported as `Accept` (the version is put in
//!   the note). This is a deliberate reference-vs-ironhttp difference to be triaged as a spec
//!   decision, not something for the adapter to hide.
//! * Header values are reported with surrounding SP/HTAB removed (see `trim_ows` below), so
//!   that the comparison is about field *content*, as for every other adapter.

use crate::{trim_ows, HeadParser, Observation, Verdict};

pub struct Httparse {
    /// Size of the header array handed to httparse; more fields are a `TooManyHeaders` error.
    pub max_headers: usize,
}

impl Default for Httparse {
    fn default() -> Self {
        // Same as hyper's default limit, so the two references share the bound.
        Httparse { max_headers: 100 }
    }
}

impl Httparse {
    /// The verdict and, for `Accept`, the number of octets httparse consumed for the head.
    pub fn parse_with_len(&self, buf: &[u8]) -> (Verdict, usize) {
        let mut headers = vec![httparse::EMPTY_HEADER; self.max_headers];
        let mut req = httparse::Request::new(&mut headers);
        match httparse::ParserConfig::default().parse_request(&mut req, buf) {
            Ok(httparse::Status::Complete(len)) => (
                Verdict::Accept {
                    method: req.method.unwrap_or("").as_bytes().to_vec(),
                    target: req.path.unwrap_or("").as_bytes().to_vec(),
                    headers: req
                        .headers
                        .iter()
                        .map(|h| (h.name.as_bytes().to_vec(), trim_ows(h.value).to_vec()))
                        .collect(),
                },
                len,
            ),
            Ok(httparse::Status::Partial) => (Verdict::Incomplete, 0),
            Err(_) => (Verdict::Reject, 0),
        }
    }
}

impl HeadParser for Httparse {
    fn name(&self) -> &'static str {
        "httparse"
    }

    fn parse(&self, buf: &[u8]) -> Verdict {
        self.observe(buf).verdict
    }

    fn observe(&self, buf: &[u8]) -> Observation {
        let mut headers = vec![httparse::EMPTY_HEADER; self.max_headers];
        let mut req = httparse::Request::new(&mut headers);
        match httparse::ParserConfig::default().parse_request(&mut req, buf) {
            Ok(httparse::Status::Complete(len)) => Observation {
                verdict: Verdict::Accept {
                    method: req.method.unwrap_or("").as_bytes().to_vec(),
                    target: req.path.unwrap_or("").as_bytes().to_vec(),
                    headers: req
                        .headers
                        .iter()
                        .map(|h| (h.name.as_bytes().to_vec(), trim_ows(h.value).to_vec()))
                        .collect(),
                },
                note: format!("HTTP/1.{} head={}B", req.version.unwrap_or(9), len),
            },
            Ok(httparse::Status::Partial) => Observation { verdict: Verdict::Incomplete, note: String::new() },
            Err(e) => Observation { verdict: Verdict::Reject, note: format!("{:?}", e) },
        }
    }
}
