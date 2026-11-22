//! Exec pieces of the canonical body serializer (M2), each proven equal to the spec
//! function of the same name in `spec/chunked.rs`.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
use crate::parse::types::*;
use crate::serialize::push_span;
use crate::spec::body_contract::BodySerializer;

verus! {

/// The lower-case hex digit octet for `d < 16`.
pub fn hexdig_of_exec(d: usize) -> (r: u8)
    requires
        d < 16,
    ensures
        r == hexdig_of(d as nat),
{
    if d < 10 {
        0x30 + d as u8
    } else {
        0x61 + (d as u8 - 10)
    }
}

/// Appends the canonical hex spelling of `n` (lower case, no leading zeros) to `out`.
/// Recursion depth is the number of digits: at most 16 for a 64-bit `usize`.
pub fn emit_hex(n: usize, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + hex_digits(n as nat),
    decreases n,
{
    if n < 16 {
        out.push(hexdig_of_exec(n));
        assert(out@ =~= old(out)@ + hex_digits(n as nat));
    } else {
        emit_hex(n / 16, out);
        out.push(hexdig_of_exec(n % 16));
        assert(out@ =~= old(out)@ + hex_digits(n as nat));
    }
}

/// Appends the canonical spelling of one chunk carrying `data` to `out`; nothing at all
/// for empty `data` (a chunk of size zero would end the body, D-032).
pub fn serialize_chunk(data: &[u8], out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + crate::spec::chunked::serialize_chunk(data@),
{
    let n = data.len();
    if n == 0 {
        assert(out@ =~= old(out)@ + crate::spec::chunked::serialize_chunk(data@));
        return ;
    }
    emit_hex(n, out);
    out.push(0x0D);
    out.push(0x0A);
    let ghost mid = out@;
    let mut i: usize = 0;
    while i < n
        invariant
            n == data@.len(),
            i <= n,
            out@ == mid + data@.subrange(0, i as int),
        decreases n - i,
    {
        out.push(data[i]);
        proof {
            assert(data@.subrange(0, i + 1) =~= data@.subrange(0, i as int).push(data@[i as int]));
        }
        i += 1;
    }
    out.push(0x0D);
    out.push(0x0A);
    proof {
        assert(data@.subrange(0, n as int) =~= data@);
        assert(out@ =~= old(out)@ + (hex_digits(n as nat) + crlf() + data@ + crlf()));
    }
}

/// Appends the canonical end of a chunked body to `out`:
///   "0" CRLF *( field-name ":" SP field-value CRLF ) CRLF
/// The trailer spans point into `buf`.
pub fn serialize_last_chunk(trailers: &Vec<FieldSpans>, buf: &[u8], out: &mut Vec<u8>)
    requires
        forall|i: int| 0 <= i < trailers@.len() ==> (#[trigger] trailers@[i]).wf(buf@.len()),
        // Only well-formed fields may be emitted: for an ill-formed field (e.g. CR LF inside
        // a value) the canonical spelling can spell something else (M1 review M-2).
        forall|i: int|
            0 <= i < trailers@.len() ==> valid_field(#[trigger] fields_view(trailers@, buf@)[i]),
    ensures
        final(out)@ == old(out)@ + crate::spec::chunked::serialize_last_chunk(fields_view(trailers@, buf@)),
{
    let ghost out0 = out@;
    let ghost t = fields_view(trailers@, buf@);
    out.push(0x30);
    out.push(0x0D);
    out.push(0x0A);
    proof {
        assert(out@ =~= out0 + last_chunk());
        assert(t.take(0) =~= Seq::<Field>::empty());
    }
    let mut i: usize = 0;
    while i < trailers.len()
        invariant
            i <= trailers@.len(),
            forall|j: int| 0 <= j < trailers@.len() ==> (#[trigger] trailers@[j]).wf(buf@.len()),
            t == fields_view(trailers@, buf@),
            out@ == out0 + last_chunk() + serialize_fields(t.take(i as int)),
        decreases trailers@.len() - i,
    {
        let f = &trailers[i];
        let ghost before = out@;
        push_span(buf, &f.name, out);
        out.push(0x3A);
        out.push(0x20);
        push_span(buf, &f.value, out);
        out.push(0x0D);
        out.push(0x0A);
        proof {
            let fv = t[i as int];
            assert(fv == f.view(buf@));
            assert(out@ =~= before + serialize_field(fv));
            lemma_serialize_fields_push(t.take(i as int), fv);
            assert(t.take(i + 1) =~= t.take(i as int).push(fv));
            assert(out@ =~= out0 + last_chunk() + serialize_fields(t.take(i + 1)));
        }
        i += 1;
    }
    out.push(0x0D);
    out.push(0x0A);
    proof {
        assert(t.take(trailers@.len() as int) =~= t);
        assert(out@ =~= out0 + crate::spec::chunked::serialize_last_chunk(t));
    }
}

/// The exec chunk serializer: implements the frozen trait `BodySerializer`.
pub struct ChunkSerializer;

impl BodySerializer for ChunkSerializer {
    fn serialize_chunk_exec(data: &[u8], out: &mut Vec<u8>) {
        serialize_chunk(data, out);
    }

    fn serialize_last_chunk_exec(trailers: &Vec<FieldSpans>, buf: &[u8], out: &mut Vec<u8>) {
        proof {
            assert forall|i: int| 0 <= i < trailers@.len() implies valid_field(
                #[trigger] fields_view(trailers@, buf@)[i],
            ) by {
                assert(fields_view(trailers@, buf@)[i] == trailers@[i].view(buf@));
            }
        }
        serialize_last_chunk(trailers, buf, out);
    }
}

} // verus!
