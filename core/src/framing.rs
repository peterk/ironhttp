//! The exec framing decision (M2): `RequestFraming` implements the frozen trait
//! `spec::body_contract::FramingDecision`.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use crate::proofs::numbers::*;
#[allow(unused_imports)]
use crate::proofs::framing::*;
use crate::parse::types::*;

verus! {

/// ASCII lower-casing of one octet.
pub fn ascii_lower_exec(b: u8) -> (r: u8)
    ensures
        r == ascii_lower(b),
{
    if 0x41 <= b && b <= 0x5A {
        b + 0x20
    } else {
        b
    }
}

/// Compares the span `s` of `buf` with `lit`, ignoring ASCII letter case.
pub fn eq_ignore_case_exec(buf: &[u8], s: &Span, lit: &[u8]) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == eq_ignore_case(s.view(buf@), lit@),
{
    let n = s.end - s.start;
    if n != lit.len() {
        return false;
    }
    let ghost v = s.view(buf@);
    let mut i: usize = 0;
    while i < n
        invariant
            s.wf(buf@.len()),
            n == s.end - s.start,
            n == lit@.len(),
            v == s.view(buf@),
            i <= n,
            forall|k: int| 0 <= k < i ==> ascii_lower(#[trigger] v[k]) == ascii_lower(lit@[k]),
        decreases n - i,
    {
        if ascii_lower_exec(buf[s.start + i]) != ascii_lower_exec(lit[i]) {
            assert(v[i as int] == buf@[s.start + i]);
            return false;
        }
        i += 1;
    }
    true
}

/// `fold_name_octet` (lower-case, then "_" read as "-").
pub fn fold_name_octet_exec(b: u8) -> (r: u8)
    ensures
        r == fold_name_octet(b),
{
    if b == 0x5F {
        0x2D
    } else {
        ascii_lower_exec(b)
    }
}

/// Compares the span `s` of `buf` with `lit` after `fold_name_octet` on both sides.
pub fn eq_folded_exec(buf: &[u8], s: &Span, lit: &[u8]) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == eq_folded(s.view(buf@), lit@),
{
    let n = s.end - s.start;
    if n != lit.len() {
        return false;
    }
    let ghost v = s.view(buf@);
    let mut i: usize = 0;
    while i < n
        invariant
            s.wf(buf@.len()),
            n == s.end - s.start,
            n == lit@.len(),
            v == s.view(buf@),
            i <= n,
            forall|k: int| 0 <= k < i ==> fold_name_octet(#[trigger] v[k]) == fold_name_octet(lit@[k]),
        decreases n - i,
    {
        if fold_name_octet_exec(buf[s.start + i]) != fold_name_octet_exec(lit[i]) {
            assert(v[i as int] == buf@[s.start + i]);
            return false;
        }
        i += 1;
    }
    true
}

/// Is the name in span `s` a framing look-alike (D-039), given whether it is exactly
/// a Transfer-Encoding (`te`) or Content-Length (`cl`) name?
pub fn is_lookalike_name(buf: &[u8], s: &Span, te: bool, cl: bool) -> (r: bool)
    requires
        s.wf(buf@.len()),
        te == eq_ignore_case(s.view(buf@), name_transfer_encoding()),
        cl == eq_ignore_case(s.view(buf@), name_content_length()),
    ensures
        r == ((eq_folded(s.view(buf@), name_content_length()) && !cl) || (eq_folded(
            s.view(buf@),
            name_transfer_encoding(),
        ) && !te)),
{
    let lit_te: [u8; 17] = [
        b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-',
        b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g',
    ];
    assert(lit_te@ =~= name_transfer_encoding());
    let lit_cl: [u8; 14] = [b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b'l', b'e', b'n', b'g', b't', b'h'];
    assert(lit_cl@ =~= name_content_length());
    let fcl = eq_folded_exec(buf, s, lit_cl.as_slice());
    let fte = eq_folded_exec(buf, s, lit_te.as_slice());
    (fcl && !cl) || (fte && !te)
}

/// Is the name in span `s` "transfer-encoding" (any letter case)?
pub fn is_te_name(buf: &[u8], s: &Span) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == eq_ignore_case(s.view(buf@), name_transfer_encoding()),
{
    let lit: [u8; 17] = [
        b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-',
        b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g',
    ];
    assert(lit@ =~= name_transfer_encoding());
    eq_ignore_case_exec(buf, s, lit.as_slice())
}

/// Is the name in span `s` "content-length" (any letter case)?
pub fn is_cl_name(buf: &[u8], s: &Span) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == eq_ignore_case(s.view(buf@), name_content_length()),
{
    let lit: [u8; 14] = [b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b'l', b'e', b'n', b'g', b't', b'h'];
    assert(lit@ =~= name_content_length());
    eq_ignore_case_exec(buf, s, lit.as_slice())
}

/// Is the value in span `s` "chunked" (any letter case)?
pub fn is_chunked_value(buf: &[u8], s: &Span) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == eq_ignore_case(s.view(buf@), coding_chunked()),
{
    let lit: [u8; 7] = [b'c', b'h', b'u', b'n', b'k', b'e', b'd'];
    assert(lit@ =~= coding_chunked());
    eq_ignore_case_exec(buf, s, lit.as_slice())
}

/// Parses a Content-Length value: canonical decimal (D-025, D-026), at most `max`.
/// Digit strings of any length are handled without overflow: the running value is
/// compared against `max` before every multiplication and addition.
pub fn parse_content_length(buf: &[u8], s: &Span, max: u64) -> (r: Option<u64>)
    requires
        s.wf(buf@.len()),
    ensures
        r is Some <==> is_content_length_value(s.view(buf@)) && decimal_value(s.view(buf@)) <= max,
        r is Some ==> r->Some_0 == decimal_value(s.view(buf@)),
{
    let ghost v = s.view(buf@);
    let n = s.end - s.start;
    if n == 0 {
        return None;
    }
    if n >= 2 && buf[s.start] == 0x30 {
        assert(v[0] == buf@[s.start as int]);
        return None;
    }
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    proof {
        assert(v.subrange(0, 0).len() == 0);
    }
    while i < n
        invariant
            s.wf(buf@.len()),
            n == s.end - s.start,
            v == s.view(buf@),
            i <= n,
            forall|k: int| 0 <= k < i ==> is_digit(#[trigger] v[k]),
            acc == decimal_value(v.subrange(0, i as int)),
            acc <= max,
        decreases n - i,
    {
        let b = buf[s.start + i];
        assert(v[i as int] == b);
        if !(0x30 <= b && b <= 0x39) {
            return None;
        }
        let d: u64 = (b - 0x30) as u64;
        proof {
            lemma_dec_take_step(v, i as int);
            lemma_dec_prefix_le(v, i + 1);
        }
        if acc > max / 10 {
            return None;
        }
        let a10: u64 = acc * 10;
        if d > max - a10 {
            return None;
        }
        acc = a10 + d;
        i += 1;
    }
    proof {
        assert(v.subrange(0, n as int) =~= v);
    }
    Some(acc)
}

/// The exec framing decision.
pub struct RequestFraming;

impl FramingDecision for RequestFraming {
    /// One pass over the field lines: counts the Transfer-Encoding and Content-Length
    /// lines and remembers the first of each; then decides as `spec::framing::request_framing`.
    fn request_framing_exec(head: &HeadSpans, buf: &[u8], limits: &BodyLimits) -> (f: FramingExec) {
        let ghost fields = head.view(buf@).fields;
        let ghost te = name_transfer_encoding();
        let ghost cl = name_content_length();
        let mut te_count: usize = 0;
        let mut cl_count: usize = 0;
        let mut te_idx: usize = 0;
        let mut cl_idx: usize = 0;
        let mut i: usize = 0;
        let mut lookalike = false;
        proof {
            assert(fields.take(0) =~= Seq::<Field>::empty());
        }
        while i < head.fields.len()
            invariant
                head.wf(buf@.len()),
                fields == head.view(buf@).fields,
                fields.len() == head.fields@.len(),
                te == name_transfer_encoding(),
                cl == name_content_length(),
                i <= head.fields@.len(),
                te_count <= i,
                cl_count <= i,
                te_count == field_values(fields.take(i as int), te).len(),
                cl_count == field_values(fields.take(i as int), cl).len(),
                te_count >= 1 ==> te_idx < i && field_values(fields.take(i as int), te)[0] == fields[te_idx as int].value,
                cl_count >= 1 ==> cl_idx < i && field_values(fields.take(i as int), cl)[0] == fields[cl_idx as int].value,
                lookalike <==> exists|j: int| 0 <= j < i && is_framing_lookalike(#[trigger] fields[j]),
            decreases head.fields@.len() - i,
        {
            let f = &head.fields[i];
            proof {
                let fv = fields[i as int];
                assert(fv == f.view(buf@));
                assert(fields.take(i + 1) =~= fields.take(i as int).push(fv));
                lemma_fv_push(fields.take(i as int), fv, te);
                lemma_fv_push(fields.take(i as int), fv, cl);
            }
            let is_te = is_te_name(buf, &f.name);
            let is_cl = is_cl_name(buf, &f.name);
            if is_te {
                if te_count == 0 {
                    te_idx = i;
                }
                te_count += 1;
            }
            if is_cl {
                if cl_count == 0 {
                    cl_idx = i;
                }
                cl_count += 1;
            }
            let la = is_lookalike_name(buf, &f.name, is_te, is_cl);
            proof {
                assert(la == is_framing_lookalike(fields[i as int]));
                if la {
                    assert(exists|j: int| 0 <= j < i + 1 && is_framing_lookalike(#[trigger] fields[j]));
                }
                if lookalike {
                    let j = choose|j: int| 0 <= j < i && is_framing_lookalike(#[trigger] fields[j]);
                    assert(0 <= j < i + 1 && is_framing_lookalike(fields[j]));
                }
            }
            lookalike = lookalike || la;
            i += 1;
        }
        proof {
            assert(fields.take(i as int) =~= fields);
        }
        if lookalike {
            assert(has_framing_lookalike(fields));
            FramingExec::Invalid
        } else if te_count == 0 && cl_count == 0 {
            FramingExec::NoBody
        } else if te_count == 1 && cl_count == 0 {
            let f = &head.fields[te_idx];
            assert(fields[te_idx as int] == f.view(buf@));
            if is_chunked_value(buf, &f.value) {
                FramingExec::Chunked
            } else {
                FramingExec::Invalid
            }
        } else if te_count == 0 && cl_count == 1 {
            let f = &head.fields[cl_idx];
            assert(fields[cl_idx as int] == f.view(buf@));
            match parse_content_length(buf, &f.value, limits.max_content_length) {
                Some(n) => FramingExec::ContentLength(n),
                None => FramingExec::Invalid,
            }
        } else {
            FramingExec::Invalid
        }
    }
}

} // verus!
