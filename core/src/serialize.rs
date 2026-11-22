//! The exec serializer: emits the canonical spelling of a parsed request head.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
use crate::parse::types::*;

verus! {

/// Appends the octets of `s` in `buf` to `out`.
pub fn push_span(buf: &[u8], s: &Span, out: &mut Vec<u8>)
    requires
        s.wf(buf@.len()),
    ensures
        final(out)@ == old(out)@ + s.view(buf@),
{
    let ghost out0 = out@;
    let mut i: usize = s.start;
    while i < s.end
        invariant
            s.start <= i <= s.end <= buf@.len(),
            out@ == out0 + buf@.subrange(s.start as int, i as int),
        decreases s.end - i,
    {
        out.push(buf[i]);
        proof {
            assert(buf@.subrange(s.start as int, i + 1) =~= buf@.subrange(s.start as int, i as int).push(
                buf@[i as int],
            ));
        }
        i += 1;
    }
    proof {
        assert(buf@.subrange(s.start as int, s.start as int) =~= Seq::<u8>::empty());
    }
}

/// Appends the canonical spelling of `head` (whose spans point into `buf`) to `out`:
///   method SP request-target SP "HTTP/1.1" CRLF *( field-name ":" SP field-value CRLF ) CRLF
/// Note (M1_SPEC_NOTES 3.3): the output can be longer than the consumed input by up to one
/// octet per field.
pub fn serialize_request_head(head: &HeadSpans, buf: &[u8], out: &mut Vec<u8>)
    requires
        head.wf(buf@.len()),
        // Only well-formed heads may be emitted: for an ill-formed head (e.g. CR LF inside a
        // value) the canonical spelling can spell a DIFFERENT head (adversarial review M-2).
        crate::spec::message::valid_request_head(head.view(buf@)),
    ensures
        final(out)@ == old(out)@ + crate::spec::grammar::serialize_request_head(head.view(buf@)),
{
    let ghost out0 = out@;
    let ghost m = head.view(buf@);
    push_span(buf, &head.method, out);
    out.push(0x20);
    push_span(buf, &head.target, out);
    out.push(0x20);
    out.push(0x48);
    out.push(0x54);
    out.push(0x54);
    out.push(0x50);
    out.push(0x2F);
    out.push(0x31);
    out.push(0x2E);
    out.push(0x31);
    out.push(0x0D);
    out.push(0x0A);
    let ghost pre = m.method + seq![SP] + m.target + seq![SP] + http_version_1_1() + crlf();
    proof {
        lemma_version_literal();
        assert(out@ =~= out0 + pre);
        assert(m.fields.take(0) =~= Seq::<Field>::empty());
    }
    let mut i: usize = 0;
    while i < head.fields.len()
        invariant
            i <= head.fields@.len(),
            head.wf(buf@.len()),
            m == head.view(buf@),
            out@ == out0 + pre + serialize_fields(m.fields.take(i as int)),
        decreases head.fields@.len() - i,
    {
        let f = &head.fields[i];
        let ghost before = out@;
        push_span(buf, &f.name, out);
        out.push(0x3A);
        out.push(0x20);
        push_span(buf, &f.value, out);
        out.push(0x0D);
        out.push(0x0A);
        proof {
            let fv = m.fields[i as int];
            assert(fv == f.view(buf@));
            assert(out@ =~= before + serialize_field(fv));
            lemma_serialize_fields_push(m.fields.take(i as int), fv);
            assert(m.fields.take(i + 1) =~= m.fields.take(i as int).push(fv));
            assert(out@ =~= out0 + pre + serialize_fields(m.fields.take(i + 1)));
        }
        i += 1;
    }
    out.push(0x0D);
    out.push(0x0A);
    proof {
        assert(m.fields.take(head.fields@.len() as int) =~= m.fields);
        assert(out@ =~= out0 + crate::spec::grammar::serialize_request_head(m));
    }
}

} // verus!
