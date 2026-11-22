//! The streaming request-head parser.
//!
//! Algorithm: look for the first CR LF CR LF that ends within `max_head_len`. A head ends
//! exactly at its first CR LF CR LF (`proofs::head::lemma_head_shape`), so that position
//! is the only place a head can end. If there is none, answer Incomplete (or Reject once
//! the buffer has reached the head limit). Otherwise parse that prefix strictly, line by
//! line, and answer Complete or Reject.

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
use crate::spec::contract::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::proofs::contract::*;
use super::types::*;
use super::line::*;

verus! {

/// Index of the first CR in `h[p..n)`, or `n` if there is none.
pub fn find_cr(h: &[u8], p: usize, n: usize) -> (q: usize)
    requires
        p <= n <= h@.len(),
    ensures
        p <= q <= n,
        forall|k: int| p <= k < q ==> #[trigger] h@[k] != CR,
        q < n ==> h@[q as int] == CR,
{
    let mut q: usize = p;
    while q < n && h[q] != 0x0D
        invariant
            p <= q <= n <= h@.len(),
            forall|k: int| p <= k < q ==> #[trigger] h@[k] != CR,
        decreases n - q,
    {
        q += 1;
    }
    q
}

/// Decides whether the whole of `h` is an accepted head, and if so returns its parse.
/// Total: no assumption on `h`.
#[verifier::loop_isolation(false)]
pub fn parse_head_exact(h: &[u8], limits: &Limits) -> (r: Option<HeadSpans>)
    ensures
        match r {
            Some(hs) => {
                &&& hs.wf(h@.len())
                &&& hs.fields@.len() <= limits.max_fields
                &&& accepts(h@, hs.view(h@), *limits)
            },
            None => forall|m: RequestHead| !accepts(h@, m, *limits),
        },
{
    let n = h.len();
    if n > limits.max_head_len {
        return None;
    }
    // ---- request-line: everything before the first CR
    let q0 = find_cr(h, 0, n);
    if q0 >= n {
        proof {
            assert forall|m: RequestHead| !accepts(h@, m, *limits) by {
                if wire_request_head(h@, m) {
                    lemma_head_shape(h@, m);
                    assert(h@[n - 4] == CR);
                }
            }
        }
        return None;
    }
    proof {
        assert forall|m: RequestHead| #[trigger] wire_request_head(h@, m) implies q0 + 4 <= n && h@[q0 + 1] == LF
            && wire_request_line(h@.subrange(0, q0 as int), m) && wire_tail(
            h@.subrange(q0 + 2, n as int),
            m.fields.skip(0),
        ) by {
            lemma_head_split(h@, m, q0 as int);
            assert(m.fields.skip(0) =~= m.fields);
        }
    }
    if n - q0 < 2 || h[q0 + 1] != 0x0A {
        return None;
    }
    let (ms, ts) = match parse_request_line(h, q0) {
        Some(x) => x,
        None => {
            return None;
        },
    };
    let ghost rl = h@.subrange(0, q0 as int);
    proof {
        // the request-line contains neither CR nor LF
        let m0 = RequestHead {
            method: rl.subrange(0, ms.end as int),
            target: rl.subrange(ms.end + 1, rl.len() - 9),
            fields: Seq::<Field>::empty(),
        };
        lemma_request_line_build(rl, ms.end as int, m0);
        lemma_request_line_facts(rl, m0);
        lemma_line_like_no_cr_lf(rl);
    }
    if q0 > limits.max_line_len {
        return None;
    }
    proof {
        assert(stretch_ok(h@, 0, limits.max_line_len as int));
        lemma_stretch_extend(h@, 0, q0 as int, limits.max_line_len as int);
    }
    // ---- field lines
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
            forall|m: RequestHead| #[trigger]
                wire_request_head(h@, m) ==> fields@.len() <= m.fields.len() && wire_tail(
                    h@.subrange(p as int, n as int),
                    m.fields.skip(fields@.len() as int),
                ),
        decreases n - p,
    {
        let q = find_cr(h, p, n);
        if q >= n {
            proof {
                assert forall|m: RequestHead| !accepts(h@, m, *limits) by {
                    if wire_request_head(h@, m) {
                        let t = h@.subrange(p as int, n as int);
                        assert(t[t.len() - 2] == h@[n - 2]);
                    }
                }
            }
            return None;
        }
        proof {
            lemma_loop_step(h@, p as int, q as int, fields@.len() as int);
        }
        if n - q < 2 || h[q + 1] != 0x0A {
            proof {
                assert forall|m: RequestHead| !accepts(h@, m, *limits) by {
                    if wire_request_head(h@, m) {
                        let t = h@.subrange(p as int, n as int);
                        assert(t[t.len() - 1] == h@[n - 1]);
                    }
                }
            }
            return None;
        }
        if q == p {
            // the empty line: it must be the end of the head
            if n - q != 2 {
                return None;
            }
            let hs = HeadSpans { method: ms, target: ts, fields: fields };
            proof {
                let m = hs.view(h@);
                assert(m.method =~= rl.subrange(0, ms.end as int));
                assert(m.target =~= rl.subrange(ms.end + 1, rl.len() - 9));
                lemma_request_line_build(rl, ms.end as int, m);
                let t = h@.subrange(p0 as int, n as int);
                assert(t.subrange(0, t.len() - 2) =~= h@.subrange(p0 as int, p as int));
                assert(wire_tail(t, m.fields));
                lemma_head_build(h@, m, q0 as int);
                lemma_stretch_extend(h@, p as int, p as int, limits.max_line_len as int);
                assert(within_limits(h@, m, *limits));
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

/// The streaming request-head parser.
///
/// `buf` holds all octets received so far that were not consumed by an earlier head.
/// The answer satisfies the frozen contract `parse_request_head_contract`. Additionally:
/// all returned spans lie inside the consumed prefix, and the number of field spans (the
/// only heap allocation) is at most `limits.max_fields`.
pub fn parse_request_head(buf: &[u8], limits: &Limits) -> (r: ParseResult)
    requires
        limits_wf(*limits),
    ensures
        parse_request_head_contract(buf@, *limits, r.view(buf@)),
        r.wf(buf@.len(), *limits),
{
    let lim = if buf.len() < limits.max_head_len {
        buf.len()
    } else {
        limits.max_head_len
    };
    let mut i: usize = 0;
    while lim - i >= 4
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
            match parse_head_exact(h, limits) {
                Some(hs) => {
                    proof {
                        lemma_view_prefix(hs, buf@, end as int);
                    }
                    return ParseResult::Complete { head: hs, consumed: end };
                },
                None => {
                    proof {
                        lemma_reject_after_dcrlf(buf@, *limits, i as int);
                    }
                    return ParseResult::Reject;
                },
            }
        }
        i += 1;
    }
    if buf.len() >= limits.max_head_len {
        proof {
            assert forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(buf@ + ext, *limits) by {
                lemma_no_dcrlf_no_accept(buf@, ext, *limits, lim as int);
            }
        }
        ParseResult::Reject
    } else {
        proof {
            let e = Seq::<u8>::empty();
            lemma_no_dcrlf_no_accept(buf@, e, *limits, lim as int);
            assert(buf@ + e =~= buf@);
        }
        ParseResult::Incomplete
    }
}

} // verus!
