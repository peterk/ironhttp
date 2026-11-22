//! M4: an answer in progress is never read as complete (truncation, D-037).

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::spec::limits::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::request::*;
#[allow(unused_imports)]
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::spec::connection::*;
#[allow(unused_imports)]
use crate::proofs::chunked::*;
#[allow(unused_imports)]
use crate::proofs::numbers::*;
#[allow(unused_imports)]
use crate::proofs::m4_head::*;
#[allow(unused_imports)]
use crate::proofs::m4_transform::*;
#[allow(unused_imports)]
use crate::proofs::m4_answer::*;
#[allow(unused_imports)]
use crate::proofs::m4_output::*;

verus! {

/// Canonical chunks without the last-chunk are never a whole chunked body.
pub proof fn lemma_chunks_never_body(pieces: Seq<Seq<u8>>, cb: Seq<u8>, chunks: Seq<Seq<u8>>, tb: Seq<u8>)
    requires
        wire_chunks(cb, chunks),
        serialize_chunks(pieces) == end_cat(cb, tb),
    ensures
        false,
    decreases pieces.len(),
{
    lemma_end_cat_first(cb, tb);
    if pieces.len() == 0 {
    } else if pieces[0].len() == 0 {
        assert(serialize_chunk(pieces[0]) =~= Seq::<u8>::empty());
        assert(serialize_chunks(pieces) =~= serialize_chunks(pieces.drop_first()));
        lemma_chunks_never_body(pieces.drop_first(), cb, chunks, tb);
    } else {
        let p0 = pieces[0];
        let size = hex_digits(p0.len());
        let r = serialize_chunks(pieces.drop_first());
        lemma_hex_digits(p0.len());
        assert(is_chunk_size(size));
        lemma_chunk_cat_def(size, p0, r);
        let x = serialize_chunks(pieces);
        assert(x == chunk_cat(size, p0, r));
        lemma_chunk_split(size, p0, r);
        let q = size.len() as int;
        let n = p0.len() as int;
        lemma_chunk_hexdigs(x, q, n);
        if chunks.len() == 0 {
            assert(cb.len() == 0);
            assert(x[0] != 0x30);
        } else {
            let (size1, r1) = lemma_chunks_first(cb, chunks);
            lemma_end_cat_chunk(size1, chunks[0], r1, tb);
            let y = end_cat(cb, tb);
            assert(y == chunk_cat(size1, chunks[0], end_cat(r1, tb)));
            lemma_chunk_split(size1, chunks[0], end_cat(r1, tb));
            assert(comparable(x, y));
            lemma_chunk_same(x, q, n, y, size1.len() as int, chunks[0].len() as int);
            assert(r == end_cat(r1, tb));
            lemma_chunks_never_body(pieces.drop_first(), r1, chunks.drop_first(), tb);
        }
    }
}

pub proof fn lemma_chunks_not_chunked_body(pieces: Seq<Seq<u8>>, d: Seq<u8>, t: Seq<Field>, bl: BodyLimits)
    requires
        wire_chunked_body(serialize_chunks(pieces), d, t, bl),
    ensures
        false,
{
    let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        serialize_chunks(pieces) == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks)
            && #[trigger] wire_field_lines(tb, t) && d == concat(chunks) && d.len() <= bl.max_content_length && tb.len()
            + 2 <= bl.max_trailer_len && t.len() <= bl.max_trailer_fields;
    lemma_end_cat_def(cb, tb);
    lemma_chunks_never_body(pieces, cb, chunks, tb);
}

pub proof fn lemma_cancel(a: Seq<u8>, r1: Seq<u8>, r2: Seq<u8>)
    requires
        a + r1 == a + r2,
    ensures
        r1 == r2,
{
    assert(r1 =~= (a + r1).subrange(a.len() as int, (a + r1).len() as int));
    assert(r2 =~= (a + r2).subrange(a.len() as int, (a + r2).len() as int));
}

/// Interim heads only are never an answer (an answer has a final head).
pub proof fn lemma_interims_not_answer(
    x: Seq<u8>,
    hs: Seq<ResponseHead>,
    ib2: Seq<u8>,
    hs2: Seq<ResponseHead>,
    hb2: Seq<u8>,
    f2: ResponseHead,
    y2: Seq<u8>,
)
    requires
        loose_interims(x, hs),
        x == ib2 + (hb2 + y2),
        loose_interims(ib2, hs2),
        wire_response_head(hb2, f2),
        is_final_status(f2.status),
    ensures
        false,
    decreases hs.len(),
{
    lemma_resp_head_shape(hb2, f2);
    if hs.len() == 0 {
        lemma_interims_empty(x);
    } else {
        let (c, r) = lemma_interims_first(x, hs);
        lemma_left_prefix(c, r);
        if hs2.len() > 0 {
            let (c2, r2) = lemma_interims_first(ib2, hs2);
            assert(x =~= c2 + (r2 + (hb2 + y2)));
            lemma_left_prefix(c2, r2 + (hb2 + y2));
            lemma_heads_cmp(c, hs[0], c2, hs2[0], x);
            lemma_cancel(c, r, r2 + (hb2 + y2));
            lemma_interims_not_answer(r, hs.drop_first(), r2, hs2.drop_first(), hb2, f2, y2);
        } else {
            lemma_interims_empty(ib2);
            assert(x =~= hb2 + y2);
            lemma_left_prefix(hb2, y2);
            lemma_heads_cmp(c, hs[0], hb2, f2, x);
        }
    }
}

/// The first answer of a stream, and the rest.
pub proof fn lemma_answers_drop_first(
    s: Seq<u8>,
    bs: Seq<Seq<u8>>,
    ms: Seq<Seq<u8>>,
    as_: Seq<Answer>,
    hl: Limits,
    bl: BodyLimits,
    eos: bool,
)
    requires
        wire_answers(s, bs, ms, as_, hl, bl, eos),
        as_.len() >= 1,
    ensures
        s == bs[0] + concat(bs.drop_first()),
        wire_answer(bs[0], ms[0], as_[0], hl, bl, eos && as_.len() == 1),
        wire_answers(concat(bs.drop_first()), bs.drop_first(), ms.drop_first(), as_.drop_first(), hl, bl, eos),
{
    assert(wire_answer(bs[0], ms[0], as_[0], hl, bl, eos && 0 == as_.len() - 1));
    let bs_ = bs.drop_first();
    let ms_ = ms.drop_first();
    let as2_ = as_.drop_first();
    assert forall|i: int| 0 <= i < as2_.len() implies wire_answer(
        #[trigger] bs_[i],
        ms_[i],
        as2_[i],
        hl,
        bl,
        eos && i == as2_.len() - 1,
    ) by {
        assert(wire_answer(bs[i + 1], ms[i + 1], as_[i + 1], hl, bl, eos && i + 1 == as_.len() - 1));
    }
}

/// The first answers of two readings are the same when neither ends the stream.
pub proof fn lemma_first_same(
    x1: Seq<u8>,
    m: Seq<u8>,
    a1: Answer,
    obl: BodyLimits,
    r1: Seq<u8>,
    x2: Seq<u8>,
    a2: Answer,
    hl2: Limits,
    bl2: BodyLimits,
    r2: Seq<u8>,
)
    requires
        loose_answer(x1, m, a1, obl, false),
        wire_answer(x2, m, a2, hl2, bl2, false),
        x1 + r1 == x2 + r2,
    ensures
        x1 == x2,
        r1 == r2,
{
    let s2 = x1 + r1;
    lemma_answer_loose(x2, m, a2, hl2, bl2, false);
    lemma_left_prefix(x1, r1);
    lemma_left_prefix(x2, r2);
    if x1.len() <= x2.len() {
        lemma_two_prefixes(x1, x2, s2);
        lemma_loose_answer_prefix(x1, m, a1, obl, false, x2, a2, bl2, false);
    } else {
        lemma_two_prefixes(x2, x1, s2);
        lemma_loose_answer_prefix(x2, m, a2, bl2, false, x1, a1, obl, false);
    }
    lemma_cancel(x1, r1, r2);
}

/// A reading of `concat(e) + rest` as answers to `ms2` starts with the answers `e` (loose
/// answers to the first methods); the rest is read as answers to the remaining methods.
pub proof fn lemma_stream_prefix_loose(
    e: Seq<Seq<u8>>,
    ms: Seq<Seq<u8>>,
    fwd: Seq<Answer>,
    obl: BodyLimits,
    rest: Seq<u8>,
    bs2: Seq<Seq<u8>>,
    ms2: Seq<Seq<u8>>,
    as2: Seq<Answer>,
    hl2: Limits,
    bl2: BodyLimits,
    eos: bool,
)
    requires
        e.len() == ms.len(),
        fwd.len() == ms.len(),
        forall|i: int| 0 <= i < e.len() ==> loose_answer(#[trigger] e[i], ms[i], fwd[i], obl, false),
        wire_answers(concat(e) + rest, bs2, ms2, as2, hl2, bl2, eos),
        ms.len() < ms2.len(),
        forall|i: int| 0 <= i < ms.len() ==> #[trigger] ms2[i] == ms[i],
    ensures
        wire_answers(
            rest,
            bs2.subrange(ms.len() as int, bs2.len() as int),
            ms2.subrange(ms.len() as int, ms2.len() as int),
            as2.subrange(ms.len() as int, as2.len() as int),
            hl2,
            bl2,
            eos,
        ),
    decreases e.len(),
{
    let n = ms.len() as int;
    if n == 0 {
        assert(concat(e) =~= Seq::<u8>::empty());
        assert(concat(e) + rest =~= rest);
        assert(bs2.subrange(0, bs2.len() as int) =~= bs2);
        assert(ms2.subrange(0, ms2.len() as int) =~= ms2);
        assert(as2.subrange(0, as2.len() as int) =~= as2);
    } else {
        let er = e.drop_first();
        let bs2_ = bs2.drop_first();
        let ms2_ = ms2.drop_first();
        let as2_ = as2.drop_first();
        let ms_ = ms.drop_first();
        let fwd_ = fwd.drop_first();
        lemma_answers_drop_first(concat(e) + rest, bs2, ms2, as2, hl2, bl2, eos);
        assert(concat(e) == e[0] + concat(er));
        assert(concat(e) + rest =~= e[0] + (concat(er) + rest));
        assert(ms2[0] == ms[0]);
        assert(loose_answer(e[0], ms[0], fwd[0], obl, false));
        lemma_first_same(e[0], ms[0], fwd[0], obl, concat(er) + rest, bs2[0], as2[0], hl2, bl2, concat(bs2_));
        assert forall|i: int| 0 <= i < er.len() implies loose_answer(#[trigger] er[i], ms_[i], fwd_[i], obl, false) by {
            assert(er[i] == e[i + 1]);
            assert(loose_answer(e[i + 1], ms[i + 1], fwd[i + 1], obl, false));
        }
        assert forall|i: int| 0 <= i < ms_.len() implies #[trigger] ms2_[i] == ms_[i] by {
            assert(ms2[i + 1] == ms[i + 1]);
        }
        lemma_stream_prefix_loose(er, ms_, fwd_, obl, rest, bs2_, ms2_, as2_, hl2, bl2, eos);
        assert(bs2_.subrange(n - 1, bs2_.len() as int) =~= bs2.subrange(n, bs2.len() as int));
        assert(ms2_.subrange(n - 1, ms2_.len() as int) =~= ms2.subrange(n, ms2.len() as int));
        assert(as2_.subrange(n - 1, as2_.len() as int) =~= as2.subrange(n, as2.len() as int));
    }
}

/// Large body limits for the proxy's own output.
pub open spec fn big_bl() -> BodyLimits {
    BodyLimits { max_content_length: 0xffff_ffff_ffff_ffffu64, max_trailer_len: 2, max_trailer_fields: 0 }
}

/// A body in progress, as written, is not a whole body of the forwarded framing.
pub proof fn lemma_progress_not_body(
    req: RequestHead,
    f: ResponseHead,
    cfg: ConnConfigView,
    bb: Seq<u8>,
    pb: Seq<u8>,
    bl2: BodyLimits,
    d: Seq<u8>,
    t: Seq<Field>,
    eos: bool,
)
    requires
        conn_config_wf(cfg),
        response_acceptable(req.method, f, cfg),
        resp_body_in_progress(response_framing(req.method, f, cfg.resp_body_limits), cfg.resp_body_limits, bb, pb),
        wire_resp_body(response_framing(req.method, forward_response_head(req, f, cfg), bl2), bl2, pb, d, t, eos),
    ensures
        false,
{
    let g = forward_response_head(req, f, cfg);
    let fr = response_framing(req.method, f, cfg.resp_body_limits);
    crate::theorems_m4::lemma_forward_framing(req, f, cfg, big_bl());
    lemma_resp_framing_same(req.method, g, bl2, big_bl());
    match fr {
        RespFraming::ContentLength(n) => {},
        RespFraming::Chunked => {
            let pieces = choose|pieces: Seq<Seq<u8>>|
                pb == #[trigger] serialize_chunks(pieces) && !has_complete_body_prefix(
                    Framing::Chunked,
                    cfg.resp_body_limits,
                    bb,
                ) && can_still_complete(Framing::Chunked, cfg.resp_body_limits, bb) && data_is_committed(
                    Framing::Chunked,
                    cfg.resp_body_limits,
                    BodyProgress { consumed: bb, data: concat(pieces) },
                );
            lemma_chunks_not_chunked_body(pieces, d, t, bl2);
        },
        RespFraming::UntilClose => {
            let pieces = choose|pieces: Seq<Seq<u8>>| pb == #[trigger] serialize_chunks(pieces) && concat(pieces) == bb;
            lemma_chunks_not_chunked_body(pieces, d, t, bl2);
        },
        _ => {},
    }
}

} // verus!
