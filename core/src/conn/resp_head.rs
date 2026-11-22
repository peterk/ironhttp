//! The streaming response-head parser: `RespHeadParser` implements the frozen trait
//! `ResponseHeadParser` (spec/conn_contract.rs).
//!
//! Algorithm (as the M1 request-head parser): look for the first CR LF CR LF that ends within
//! `max_head_len`. A response head ends exactly at its first CR LF CR LF
//! (`proofs::m4_head::lemma_resp_head_shape`). If there is none, answer Incomplete (or Reject
//! once the buffer has reached the head limit). Otherwise parse that prefix strictly: the status
//! line, then the field lines with the M1 field-line parser, and answer Complete or Reject.

use vstd::prelude::*;
use vstd::slice::slice_subrange;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
use crate::spec::limits::*;
#[allow(unused_imports)]
use crate::spec::response::*;
use crate::spec::conn_contract::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::proofs::contract::*;
#[allow(unused_imports)]
use crate::proofs::m4_head::*;
#[allow(unused_imports)]
use crate::proofs::m4_exec_head::*;
use crate::parse::types::*;
use crate::parse::line::*;
use crate::parse::head::find_cr;

verus! {

fn is_reason_octet(b: u8) -> (r: bool)
    ensures
        r == (is_ows_byte(b) || is_field_vchar(b)),
{
    b == 0x20 || b == 0x09 || (0x21 <= b && b <= 0x7E) || 0x80 <= b
}

/// The status line `h[0..q)`: its status, or None when it is no status line.
pub fn parse_status_line(h: &[u8], q: usize) -> (r: Option<u16>)
    requires
        q <= h@.len(),
    ensures
        match r {
            Some(s) => status_line_at(h@.subrange(0, q as int)) && s as nat == status_value(h@.subrange(0, q as int)),
            None => forall|g: ResponseHead| !wire_status_line(#[trigger] h@.subrange(0, q as int), g),
        },
{
    let ghost line = h@.subrange(0, q as int);
    proof {
        assert forall|g: ResponseHead| wire_status_line(#[trigger] h@.subrange(0, q as int), g) implies status_line_at(
            line,
        ) by {
            lemma_status_line_at(line, g);
        }
        lemma_version_literal();
    }
    if q < 13 {
        return None;
    }
    proof {
        assert forall|k: int| 0 <= k < q implies #[trigger] line[k] == h@[k] by {}
    }
    if !(h[0] == 0x48 && h[1] == 0x54 && h[2] == 0x54 && h[3] == 0x50 && h[4] == 0x2F && h[5] == 0x31 && h[6] == 0x2E
        && h[7] == 0x31 && h[8] == 0x20) {
        proof {
            assert forall|g: ResponseHead| !wire_status_line(#[trigger] h@.subrange(0, q as int), g) by {
                if wire_status_line(line, g) {
                    lemma_status_line_at(line, g);
                    assert(line.subrange(0, 8)[0] == line[0]);
                    assert(line.subrange(0, 8)[1] == line[1]);
                    assert(line.subrange(0, 8)[2] == line[2]);
                    assert(line.subrange(0, 8)[3] == line[3]);
                    assert(line.subrange(0, 8)[4] == line[4]);
                    assert(line.subrange(0, 8)[5] == line[5]);
                    assert(line.subrange(0, 8)[6] == line[6]);
                    assert(line.subrange(0, 8)[7] == line[7]);
                }
            }
        }
        return None;
    }
    proof {
        assert(line.subrange(0, 8) =~= http_version_1_1());
    }
    let d0 = h[9];
    let d1 = h[10];
    let d2 = h[11];
    if !(0x30 <= d0 && d0 <= 0x39 && 0x30 <= d1 && d1 <= 0x39 && 0x30 <= d2 && d2 <= 0x39 && h[12] == 0x20) {
        return None;
    }
    let s: u16 = 100 * (d0 - 0x30) as u16 + 10 * (d1 - 0x30) as u16 + (d2 - 0x30) as u16;
    assert(s as nat == status_value(line));
    if s < 100 || s > 599 {
        return None;
    }
    let mut i: usize = 13;
    while i < q
        invariant
            13 <= i <= q <= h@.len(),
            line == h@.subrange(0, q as int),
            forall|k: int| 13 <= k < i ==> is_ows_byte(#[trigger] h@[k]) || is_field_vchar(h@[k]),
        decreases q - i,
    {
        if !is_reason_octet(h[i]) {
            proof {
                assert forall|g: ResponseHead| !wire_status_line(#[trigger] h@.subrange(0, q as int), g) by {
                    if wire_status_line(line, g) {
                        lemma_status_line_at(line, g);
                        let rr = line.subrange(13, line.len() as int);
                        assert(rr[i - 13] == h@[i as int]);
                    }
                }
            }
            return None;
        }
        i += 1;
    }
    proof {
        let rr = line.subrange(13, line.len() as int);
        assert forall|k: int| 0 <= k < rr.len() implies is_ows_byte(#[trigger] rr[k]) || is_field_vchar(rr[k]) by {
            assert(rr[k] == h@[k + 13]);
        }
        assert(status_line_at(line));
    }
    Some(s)
}

/// Decides whether the whole of `h` is an accepted response head; if so returns its parse.
#[verifier::loop_isolation(false)]
pub fn parse_resp_head_exact(h: &[u8], limits: &Limits) -> (r: Option<ResponseHeadSpans>)
    ensures
        match r {
            Some(hs) => {
                &&& hs.wf(h@.len())
                &&& hs.fields@.len() <= limits.max_fields
                &&& resp_accepts(h@, hs.view(h@), *limits)
            },
            None => forall|g: ResponseHead| !resp_accepts(h@, g, *limits),
        },
{
    let n = h.len();
    if n > limits.max_head_len {
        return None;
    }
    let q0 = find_cr(h, 0, n);
    if q0 >= n {
        proof {
            assert forall|g: ResponseHead| !resp_accepts(h@, g, *limits) by {
                if wire_response_head(h@, g) {
                    lemma_resp_head_shape(h@, g);
                    assert(h@[n - 4] == CR);
                }
            }
        }
        return None;
    }
    proof {
        assert forall|g: ResponseHead| #[trigger] wire_response_head(h@, g) implies q0 + 4 <= n && h@[q0 + 1] == LF
            && wire_status_line(h@.subrange(0, q0 as int), g) && wire_tail(
            h@.subrange(q0 + 2, n as int),
            g.fields.skip(0),
        ) by {
            lemma_resp_split(h@, g, q0 as int);
            assert(g.fields.skip(0) =~= g.fields);
        }
    }
    if n - q0 < 2 || h[q0 + 1] != 0x0A {
        return None;
    }
    let status = match parse_status_line(h, q0) {
        Some(s) => s,
        None => {
            return None;
        },
    };
    let ghost rl = h@.subrange(0, q0 as int);
    let reason = Span { start: 13, end: q0 };
    proof {
        let g0 = ResponseHead { status: status_value(rl), reason: rl.subrange(13, rl.len() as int), fields: Seq::<Field>::empty() };
        lemma_status_line_build(rl, Seq::<Field>::empty());
        lemma_status_line_facts(rl, g0);
        lemma_line_like_no_cr_lf(rl);
        assert(reason.view(h@) =~= rl.subrange(13, rl.len() as int));
    }
    if q0 > limits.max_line_len {
        return None;
    }
    proof {
        assert(stretch_ok(h@, 0, limits.max_line_len as int));
        lemma_stretch_extend(h@, 0, q0 as int, limits.max_line_len as int);
    }
    let ghost p0 = q0 + 2;
    let mut fields: Vec<FieldSpans> = Vec::new();
    let mut p: usize = q0 + 2;
    proof {
        assert(h@.subrange(p0 as int, p as int).len() == 0);
    }
    loop
        invariant
            n == h@.len(),
            p0 == q0 + 2,
            p0 <= p <= n,
            h@[p - 1] == LF,
            fields@.len() <= limits.max_fields,
            forall|i: int| 0 <= i < fields@.len() ==> (#[trigger] fields@[i]).wf(n as nat),
            wire_field_lines(h@.subrange(p0 as int, p as int), fields_view(fields@, h@)),
            stretch_ok(h@, p as int, limits.max_line_len as int),
            forall|g: ResponseHead| #[trigger]
                wire_response_head(h@, g) ==> fields@.len() <= g.fields.len() && wire_tail(
                    h@.subrange(p as int, n as int),
                    g.fields.skip(fields@.len() as int),
                ),
        decreases n - p,
    {
        let q = find_cr(h, p, n);
        if q >= n {
            proof {
                assert forall|g: ResponseHead| !resp_accepts(h@, g, *limits) by {
                    if wire_response_head(h@, g) {
                        let t = h@.subrange(p as int, n as int);
                        assert(t[t.len() - 2] == h@[n - 2]);
                    }
                }
            }
            return None;
        }
        proof {
            lemma_resp_loop_step(h@, p as int, q as int, fields@.len() as int);
        }
        if n - q < 2 || h[q + 1] != 0x0A {
            proof {
                assert forall|g: ResponseHead| !resp_accepts(h@, g, *limits) by {
                    if wire_response_head(h@, g) {
                        let t = h@.subrange(p as int, n as int);
                        assert(t[t.len() - 1] == h@[n - 1]);
                    }
                }
            }
            return None;
        }
        if q == p {
            if n - q != 2 {
                return None;
            }
            let hs = ResponseHeadSpans { status: status, reason: reason, fields: fields };
            proof {
                let g = hs.view(h@);
                assert(g.reason =~= rl.subrange(13, rl.len() as int));
                lemma_status_line_build(rl, g.fields);
                let t = h@.subrange(p0 as int, n as int);
                assert(t.subrange(0, t.len() - 2) =~= h@.subrange(p0 as int, p as int));
                assert(wire_tail(t, g.fields));
                lemma_resp_build(h@, g, q0 as int);
                lemma_stretch_extend(h@, p as int, p as int, limits.max_line_len as int);
                assert(within_limits(h@, fields_only(g.fields), *limits));
            }
            return Some(hs);
        }
        let fsp = match parse_field_line(h, p, q) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        let ghost line = h@.subrange(p as int, q as int);
        proof {
            lemma_field_line_facts(line, fsp.view(h@));
            lemma_line_like_no_cr_lf(line);
        }
        if fields.len() >= limits.max_fields {
            return None;
        }
        if q - p > limits.max_line_len {
            return None;
        }
        proof {
            let a = h@.subrange(p0 as int, p as int);
            lemma_field_lines_push(a, fields_view(fields@, h@), line, fsp.view(h@));
            assert(h@.subrange(p0 as int, q + 2) =~= a + line + crlf());
            assert(fields_view(fields@.push(fsp), h@) =~= fields_view(fields@, h@).push(fsp.view(h@)));
            lemma_stretch_extend(h@, p as int, q as int, limits.max_line_len as int);
        }
        fields.push(fsp);
        p = q + 2;
    }
}

/// The view of spans inside a prefix is the same in the prefix and in the whole buffer.
pub proof fn lemma_resp_view_prefix(hs: ResponseHeadSpans, buf: Seq<u8>, end: int)
    requires
        0 <= end <= buf.len(),
        hs.wf(end as nat),
    ensures
        hs.view(buf.subrange(0, end)) == hs.view(buf),
{
    let h = buf.subrange(0, end);
    assert(hs.reason.view(h) =~= hs.reason.view(buf));
    assert forall|i: int| 0 <= i < hs.fields@.len() implies fields_view(hs.fields@, h)[i] == fields_view(
        hs.fields@,
        buf,
    )[i] by {
        let f = hs.fields@[i];
        assert(f.wf(end as nat));
        assert(f.name.view(h) =~= f.name.view(buf));
        assert(f.value.view(h) =~= f.value.view(buf));
    }
    assert(fields_view(hs.fields@, h) =~= fields_view(hs.fields@, buf));
}

/// The exec response-head parser.
pub struct RespHeadParser;

impl ResponseHeadParser for RespHeadParser {
    fn parse_response_head(buf: &[u8], limits: &Limits) -> (r: ResponseParseResult) {
        let lim = if buf.len() < limits.max_head_len {
            buf.len()
        } else {
            limits.max_head_len
        };
        let mut i: usize = 0;
        while lim >= 4 && lim - i >= 4
            invariant
                i <= lim <= buf@.len(),
                lim <= limits.max_head_len,
                lim == limits.max_head_len || lim == buf@.len(),
                forall|k: int| 0 <= k < i ==> !#[trigger] dcrlf_at(buf@, k),
            decreases lim - i,
        {
            if buf[i] == 0x0D && buf[i + 1] == 0x0A && buf[i + 2] == 0x0D && buf[i + 3] == 0x0A {
                let end = i + 4;
                let h = slice_subrange(buf, 0, end);
                assert(dcrlf_at(buf@, i as int));
                match parse_resp_head_exact(h, limits) {
                    Some(hs) => {
                        proof {
                            lemma_resp_view_prefix(hs, buf@, end as int);
                            assert(hs.wf(buf@.len()));
                        }
                        return ResponseParseResult::Complete { head: hs, consumed: end };
                    },
                    None => {
                        proof {
                            lemma_resp_reject_after_dcrlf(buf@, *limits, i as int);
                        }
                        return ResponseParseResult::Reject;
                    },
                }
            }
            i += 1;
        }
        proof {
            assert forall|k: int| 0 <= k && k + 4 <= lim implies !#[trigger] dcrlf_at(buf@, k) by {
                assert(k < i);
            }
        }
        if buf.len() >= limits.max_head_len {
            proof {
                assert forall|ext: Seq<u8>| !#[trigger] resp_has_accepted_prefix(buf@ + ext, *limits) by {
                    lemma_resp_no_dcrlf_no_accept(buf@, ext, *limits, lim as int);
                }
            }
            ResponseParseResult::Reject
        } else {
            proof {
                let e = Seq::<u8>::empty();
                lemma_resp_no_dcrlf_no_accept(buf@, e, *limits, lim as int);
                assert(buf@ + e =~= buf@);
            }
            ResponseParseResult::Incomplete
        }
    }
}

} // verus!
