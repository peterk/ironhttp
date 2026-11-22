//! M4: reading answers. One answer has one reading and is prefix-free (unless delimited by the
//! end of the stream); a stream of answers has one reading, whatever the limits.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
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
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::proofs::m3_stream::*;
#[allow(unused_imports)]
use crate::proofs::m4_head::*;

verus! {

// ------------------------------------------------------------------ prefixes

pub proof fn lemma_two_prefixes(a: Seq<u8>, b: Seq<u8>, x: Seq<u8>)
    requires
        a.is_prefix_of(x),
        b.is_prefix_of(x),
        a.len() <= b.len(),
    ensures
        a.is_prefix_of(b),
{
    assert(b.subrange(0, a.len() as int) =~= a) by {
        assert forall|k: int| 0 <= k < a.len() implies b.subrange(0, a.len() as int)[k] == a[k] by {
            assert(x.subrange(0, a.len() as int)[k] == x[k]);
            assert(x.subrange(0, b.len() as int)[k] == x[k]);
        }
    }
}

pub proof fn lemma_prefix_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        a.is_prefix_of(b),
        b.is_prefix_of(c),
    ensures
        a.is_prefix_of(c),
{
    assert(c.subrange(0, a.len() as int) =~= a) by {
        assert forall|k: int| 0 <= k < a.len() implies c.subrange(0, a.len() as int)[k] == a[k] by {
            assert(b.subrange(0, a.len() as int)[k] == b[k]);
            assert(c.subrange(0, b.len() as int)[k] == c[k]);
        }
    }
}

pub proof fn lemma_left_prefix(a: Seq<u8>, b: Seq<u8>)
    ensures
        a.is_prefix_of(a + b),
{
    assert((a + b).subrange(0, a.len() as int) =~= a);
}

/// Dropping the same first piece of both.
pub proof fn lemma_prefix_drop(c: Seq<u8>, r1: Seq<u8>, r2: Seq<u8>)
    requires
        (c + r1).is_prefix_of(c + r2),
    ensures
        r1.is_prefix_of(r2),
{
    let n = c.len() as int;
    assert(r2.subrange(0, r1.len() as int) =~= r1) by {
        assert forall|k: int| 0 <= k < r1.len() implies r2.subrange(0, r1.len() as int)[k] == r1[k] by {
            assert((c + r1)[n + k] == r1[k]);
            assert((c + r2)[n + k] == r2[k]);
            assert((c + r2).subrange(0, (c + r1).len() as int)[n + k] == (c + r2)[n + k]);
        }
    }
}

/// Two response heads at the start of one stream are the same.
pub proof fn lemma_heads_cmp(c1: Seq<u8>, g1: ResponseHead, c2: Seq<u8>, g2: ResponseHead, x: Seq<u8>)
    requires
        wire_response_head(c1, g1),
        wire_response_head(c2, g2),
        c1.is_prefix_of(x),
        c2.is_prefix_of(x),
    ensures
        c1 == c2,
        g1 == g2,
{
    if c1.len() <= c2.len() {
        lemma_two_prefixes(c1, c2, x);
        lemma_resp_prefix_free(c1, g1, c2, g2);
    } else {
        lemma_two_prefixes(c2, c1, x);
        lemma_resp_prefix_free(c2, g2, c1, g1);
    }
    lemma_resp_head_unique(c1, g1, g2);
}

// ------------------------------------------------------------------ interim heads

/// Interim heads without limits.
pub open spec fn loose_interims(ib: Seq<u8>, hs: Seq<ResponseHead>) -> bool {
    exists|ibs: Seq<Seq<u8>>|
        ibs.len() == hs.len() && ib == #[trigger] concat(ibs) && forall|k: int|
            0 <= k < hs.len() ==> #[trigger] wire_response_head(ibs[k], hs[k]) && is_interim_status(hs[k].status)
}

pub proof fn lemma_interims_loose(ib: Seq<u8>, hs: Seq<ResponseHead>, hl: Limits)
    requires
        wire_interims(ib, hs, hl),
    ensures
        loose_interims(ib, hs),
{
    let ibs = choose|ibs: Seq<Seq<u8>>|
        ibs.len() == hs.len() && ib == #[trigger] concat(ibs) && forall|k: int|
            0 <= k < hs.len() ==> #[trigger] resp_accepts(ibs[k], hs[k], hl) && is_interim_status(hs[k].status);
    assert forall|k: int| 0 <= k < hs.len() implies #[trigger] wire_response_head(ibs[k], hs[k]) && is_interim_status(
        hs[k].status,
    ) by {
        assert(resp_accepts(ibs[k], hs[k], hl));
    }
}

/// The first interim head and the rest.
pub proof fn lemma_interims_first(ib: Seq<u8>, hs: Seq<ResponseHead>) -> (r: (Seq<u8>, Seq<u8>))
    requires
        loose_interims(ib, hs),
        hs.len() > 0,
    ensures
        ib == r.0 + r.1,
        wire_response_head(r.0, hs[0]),
        is_interim_status(hs[0].status),
        loose_interims(r.1, hs.drop_first()),
{
    let ibs = choose|ibs: Seq<Seq<u8>>|
        ibs.len() == hs.len() && ib == #[trigger] concat(ibs) && forall|k: int|
            0 <= k < hs.len() ==> #[trigger] wire_response_head(ibs[k], hs[k]) && is_interim_status(hs[k].status);
    let rest = ibs.drop_first();
    let hr = hs.drop_first();
    assert(concat(ibs) == ibs[0] + concat(rest));
    assert forall|k: int| 0 <= k < hr.len() implies #[trigger] wire_response_head(rest[k], hr[k]) && is_interim_status(
        hr[k].status,
    ) by {
        assert(rest[k] == ibs[k + 1]);
        assert(hr[k] == hs[k + 1]);
    }
    assert(wire_response_head(ibs[0], hs[0]));
    (ibs[0], concat(rest))
}

pub proof fn lemma_interims_empty(ib: Seq<u8>)
    requires
        loose_interims(ib, Seq::<ResponseHead>::empty()),
    ensures
        ib.len() == 0,
{
    let ibs = choose|ibs: Seq<Seq<u8>>|
        ibs.len() == 0 && ib == #[trigger] concat(ibs) && forall|k: int|
            0 <= k < 0 ==> #[trigger] wire_response_head(ibs[k], Seq::<ResponseHead>::empty()[k]) && is_interim_status(
                Seq::<ResponseHead>::empty()[k].status,
            );
}

/// The heads of two answers at the start of one stream, the first a prefix of the second.
pub proof fn lemma_heads_prefix(
    ib1: Seq<u8>,
    hs1: Seq<ResponseHead>,
    hb1: Seq<u8>,
    f1: ResponseHead,
    y1: Seq<u8>,
    ib2: Seq<u8>,
    hs2: Seq<ResponseHead>,
    hb2: Seq<u8>,
    f2: ResponseHead,
    y2: Seq<u8>,
)
    requires
        loose_interims(ib1, hs1),
        wire_response_head(hb1, f1),
        is_final_status(f1.status),
        loose_interims(ib2, hs2),
        wire_response_head(hb2, f2),
        is_final_status(f2.status),
        (ib1 + (hb1 + y1)).is_prefix_of(ib2 + (hb2 + y2)),
    ensures
        ib1 == ib2,
        hs1 == hs2,
        hb1 == hb2,
        f1 == f2,
    decreases hs1.len(),
{
    let x1 = ib1 + (hb1 + y1);
    let x2 = ib2 + (hb2 + y2);
    if hs1.len() > 0 {
        let (c1, r1) = lemma_interims_first(ib1, hs1);
        assert(x1 =~= c1 + (r1 + (hb1 + y1)));
        lemma_left_prefix(c1, r1 + (hb1 + y1));
        lemma_prefix_trans(c1, x1, x2);
        if hs2.len() > 0 {
            let (c2, r2) = lemma_interims_first(ib2, hs2);
            assert(x2 =~= c2 + (r2 + (hb2 + y2)));
            lemma_left_prefix(c2, r2 + (hb2 + y2));
            lemma_heads_cmp(c1, hs1[0], c2, hs2[0], x2);
            lemma_prefix_drop(c1, r1 + (hb1 + y1), r2 + (hb2 + y2));
            lemma_heads_prefix(r1, hs1.drop_first(), hb1, f1, y1, r2, hs2.drop_first(), hb2, f2, y2);
            assert(hs1 =~= hs2) by {
                assert forall|k: int| 0 <= k < hs1.len() implies hs1[k] == hs2[k] by {
                    if k > 0 {
                        assert(hs1[k] == hs1.drop_first()[k - 1]);
                        assert(hs2[k] == hs2.drop_first()[k - 1]);
                    }
                }
            }
        } else {
            lemma_interims_empty(ib2);
            assert(x2 =~= hb2 + y2);
            lemma_left_prefix(hb2, y2);
            lemma_heads_cmp(c1, hs1[0], hb2, f2, x2);
        }
    } else {
        lemma_interims_empty(ib1);
        assert(x1 =~= hb1 + y1);
        lemma_left_prefix(hb1, y1);
        lemma_prefix_trans(hb1, x1, x2);
        if hs2.len() > 0 {
            let (c2, r2) = lemma_interims_first(ib2, hs2);
            assert(x2 =~= c2 + (r2 + (hb2 + y2)));
            lemma_left_prefix(c2, r2 + (hb2 + y2));
            lemma_heads_cmp(hb1, f1, c2, hs2[0], x2);
        } else {
            lemma_interims_empty(ib2);
            assert(x2 =~= hb2 + y2);
            lemma_left_prefix(hb2, y2);
            lemma_heads_cmp(hb1, f1, hb2, f2, x2);
            assert(hs1 =~= hs2);
            assert(ib1 =~= ib2);
        }
    }
}

// ------------------------------------------------------------------ bodies

/// Two framings of one head under different limits, neither refused, are the same.
pub proof fn lemma_resp_framing_same(m: Seq<u8>, h: ResponseHead, bl1: BodyLimits, bl2: BodyLimits)
    requires
        !(response_framing(m, h, bl1) is Invalid),
        !(response_framing(m, h, bl2) is Invalid),
    ensures
        response_framing(m, h, bl1) == response_framing(m, h, bl2),
{
    let fo = fields_only(h.fields);
    assert(request_framing(fo, any_length(bl1)) == request_framing(fo, any_length(bl2)));
    if !(request_framing(fo, bl1) is Invalid) && !(request_framing(fo, bl2) is Invalid) {
        if bl1.max_content_length <= bl2.max_content_length {
            lemma_framing_mono(fo, bl1, bl2);
        } else {
            lemma_framing_mono(fo, bl2, bl1);
        }
    }
}

/// Response bodies of one framing, the first a prefix of the second: the same.
pub proof fn lemma_resp_body_prefix(
    f: RespFraming,
    bl1: BodyLimits,
    b1: Seq<u8>,
    d1: Seq<u8>,
    t1: Seq<Field>,
    e1: bool,
    bl2: BodyLimits,
    b2: Seq<u8>,
    d2: Seq<u8>,
    t2: Seq<Field>,
    e2: bool,
)
    requires
        wire_resp_body(f, bl1, b1, d1, t1, e1),
        wire_resp_body(f, bl2, b2, d2, t2, e2),
        b1.is_prefix_of(b2),
        e1 ==> b1.len() == b2.len(),
    ensures
        b1 == b2,
        d1 == d2,
        t1 == t2,
{
    let bl = max_bl(bl1, bl2);
    match f {
        RespFraming::UntilClose => {
            assert(b1 =~= b2);
            assert(t1 =~= t2);
        },
        RespFraming::Invalid => {},
        _ => {
            let g = match f {
                RespFraming::NoBody => Framing::NoBody,
                RespFraming::ContentLength(n) => Framing::ContentLength(n),
                _ => Framing::Chunked,
            };
            assert(wire_body(g, bl1, b1, d1, t1));
            assert(wire_body(g, bl2, b2, d2, t2));
            lemma_body_mono(g, bl1, bl, b1, d1, t1);
            lemma_body_mono(g, bl2, bl, b2, d2, t2);
            crate::theorems_m2::lemma_wire_body_unique(g, bl, b1, d1, t1, b2, d2, t2);
        },
    }
}

// ------------------------------------------------------------------ answers

/// An answer without head limits.
pub open spec fn loose_answer(bytes: Seq<u8>, m: Seq<u8>, a: Answer, bl: BodyLimits, eos: bool) -> bool {
    exists|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        bytes == #[trigger] (ib + hb + bb) && loose_interims(ib, a.interim) && wire_response_head(hb, a.response.head)
            && is_final_status(a.response.head.status) && wire_resp_body(
            response_framing(m, a.response.head, bl),
            bl,
            bb,
            a.response.body,
            a.response.trailers,
            eos,
        )
}

pub proof fn lemma_answer_loose(b: Seq<u8>, m: Seq<u8>, a: Answer, hl: Limits, bl: BodyLimits, eos: bool)
    requires
        wire_answer(b, m, a, hl, bl, eos),
    ensures
        loose_answer(b, m, a, bl, eos),
{
    let (ib, hb, bb) = choose|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        b == #[trigger] (ib + hb + bb) && wire_interims(ib, a.interim, hl) && resp_accepts(hb, a.response.head, hl)
            && is_final_status(a.response.head.status) && wire_resp_body(
            response_framing(m, a.response.head, bl),
            bl,
            bb,
            a.response.body,
            a.response.trailers,
            eos,
        );
    lemma_interims_loose(ib, a.interim, hl);
}

/// Two answers to the same method, the first a prefix of the second (and not delimited by the
/// end of the stream unless it is the whole second one), under any limits: the same.
pub proof fn lemma_loose_answer_prefix(
    b1: Seq<u8>,
    m: Seq<u8>,
    a1: Answer,
    bl1: BodyLimits,
    e1: bool,
    b2: Seq<u8>,
    a2: Answer,
    bl2: BodyLimits,
    e2: bool,
)
    requires
        loose_answer(b1, m, a1, bl1, e1),
        loose_answer(b2, m, a2, bl2, e2),
        b1.is_prefix_of(b2),
        e1 ==> b1.len() == b2.len(),
    ensures
        b1 == b2,
        a1 == a2,
{
    let (ib1, hb1, bb1) = choose|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        b1 == #[trigger] (ib + hb + bb) && loose_interims(ib, a1.interim) && wire_response_head(hb, a1.response.head)
            && is_final_status(a1.response.head.status) && wire_resp_body(
            response_framing(m, a1.response.head, bl1),
            bl1,
            bb,
            a1.response.body,
            a1.response.trailers,
            e1,
        );
    let (ib2, hb2, bb2) = choose|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        b2 == #[trigger] (ib + hb + bb) && loose_interims(ib, a2.interim) && wire_response_head(hb, a2.response.head)
            && is_final_status(a2.response.head.status) && wire_resp_body(
            response_framing(m, a2.response.head, bl2),
            bl2,
            bb,
            a2.response.body,
            a2.response.trailers,
            e2,
        );
    assert(b1 =~= ib1 + (hb1 + bb1));
    assert(b2 =~= ib2 + (hb2 + bb2));
    lemma_heads_prefix(ib1, a1.interim, hb1, a1.response.head, bb1, ib2, a2.interim, hb2, a2.response.head, bb2);
    let h = a1.response.head;
    assert(b1 =~= (ib1 + hb1) + bb1);
    assert(b2 =~= (ib1 + hb1) + bb2);
    lemma_prefix_drop(ib1 + hb1, bb1, bb2);
    lemma_resp_framing_same(m, h, bl1, bl2);
    lemma_resp_body_prefix(
        response_framing(m, h, bl1),
        bl1,
        bb1,
        a1.response.body,
        a1.response.trailers,
        e1,
        bl2,
        bb2,
        a2.response.body,
        a2.response.trailers,
        e2,
    );
    assert(a1.response == a2.response);
}

pub proof fn lemma_answer_prefix(
    b1: Seq<u8>,
    m: Seq<u8>,
    a1: Answer,
    hl1: Limits,
    bl1: BodyLimits,
    e1: bool,
    b2: Seq<u8>,
    a2: Answer,
    hl2: Limits,
    bl2: BodyLimits,
    e2: bool,
)
    requires
        wire_answer(b1, m, a1, hl1, bl1, e1),
        wire_answer(b2, m, a2, hl2, bl2, e2),
        b1.is_prefix_of(b2),
        e1 ==> b1.len() == b2.len(),
    ensures
        b1 == b2,
        a1 == a2,
{
    lemma_answer_loose(b1, m, a1, hl1, bl1, e1);
    lemma_answer_loose(b2, m, a2, hl2, bl2, e2);
    lemma_loose_answer_prefix(b1, m, a1, bl1, e1, b2, a2, bl2, e2);
}

/// A stream of answers has one reading, whatever the limits and the end-of-stream flag.
pub proof fn lemma_answers_unique(
    s: Seq<u8>,
    ms: Seq<Seq<u8>>,
    bs1: Seq<Seq<u8>>,
    a1: Seq<Answer>,
    hl1: Limits,
    bl1: BodyLimits,
    e1: bool,
    bs2: Seq<Seq<u8>>,
    a2: Seq<Answer>,
    hl2: Limits,
    bl2: BodyLimits,
    e2: bool,
)
    requires
        wire_answers(s, bs1, ms, a1, hl1, bl1, e1),
        wire_answers(s, bs2, ms, a2, hl2, bl2, e2),
    ensures
        bs1 == bs2,
        a1 == a2,
    decreases ms.len(),
{
    if ms.len() == 0 {
        assert(bs1 =~= bs2);
        assert(a1 =~= a2);
    } else {
        let n = ms.len();
        let x1 = bs1[0];
        let x2 = bs2[0];
        let r1 = concat(bs1.drop_first());
        let r2 = concat(bs2.drop_first());
        assert(s == x1 + r1);
        assert(s == x2 + r2);
        assert(wire_answer(x1, ms[0], a1[0], hl1, bl1, e1 && 0 == n - 1));
        assert(wire_answer(x2, ms[0], a2[0], hl2, bl2, e2 && 0 == n - 1));
        lemma_left_prefix(x1, r1);
        lemma_left_prefix(x2, r2);
        if n == 1 {
            assert(bs1.drop_first().len() == 0);
            assert(bs2.drop_first().len() == 0);
            assert(r1 =~= Seq::<u8>::empty());
            assert(r2 =~= Seq::<u8>::empty());
            assert(x1 =~= x2);
        }
        if x1.len() <= x2.len() {
            lemma_two_prefixes(x1, x2, s);
            lemma_answer_prefix(x1, ms[0], a1[0], hl1, bl1, e1 && 0 == n - 1, x2, a2[0], hl2, bl2, e2 && 0 == n - 1);
        } else {
            lemma_two_prefixes(x2, x1, s);
            lemma_answer_prefix(x2, ms[0], a2[0], hl2, bl2, e2 && 0 == n - 1, x1, a1[0], hl1, bl1, e1 && 0 == n - 1);
        }
        assert(r1 =~= r2) by {
            assert forall|k: int| 0 <= k < r1.len() implies r1[k] == r2[k] by {
                assert(s[x1.len() + k] == r1[k]);
                assert(s[x2.len() + k] == r2[k]);
            }
        }
        let ms_ = ms.drop_first();
        let bs1_ = bs1.drop_first();
        let bs2_ = bs2.drop_first();
        let a1_ = a1.drop_first();
        let a2_ = a2.drop_first();
        assert forall|i: int| 0 <= i < a1_.len() implies wire_answer(
            #[trigger] bs1_[i],
            ms_[i],
            a1_[i],
            hl1,
            bl1,
            e1 && i == a1_.len() - 1,
        ) by {
            assert(wire_answer(bs1[i + 1], ms[i + 1], a1[i + 1], hl1, bl1, e1 && i + 1 == a1.len() - 1));
        }
        assert forall|i: int| 0 <= i < a2_.len() implies wire_answer(
            #[trigger] bs2_[i],
            ms_[i],
            a2_[i],
            hl2,
            bl2,
            e2 && i == a2_.len() - 1,
        ) by {
            assert(wire_answer(bs2[i + 1], ms[i + 1], a2[i + 1], hl2, bl2, e2 && i + 1 == a2.len() - 1));
        }
        assert(wire_answers(r1, bs1_, ms_, a1_, hl1, bl1, e1));
        assert(wire_answers(r1, bs2_, ms_, a2_, hl2, bl2, e2));
        lemma_answers_unique(r1, ms_, bs1_, a1_, hl1, bl1, e1, bs2_, a2_, hl2, bl2, e2);
        assert(bs1 =~= bs2) by {
            assert forall|k: int| 0 <= k < bs1.len() implies bs1[k] == bs2[k] by {
                if k > 0 {
                    assert(bs1[k] == bs1_[k - 1]);
                    assert(bs2[k] == bs2_[k - 1]);
                }
            }
        }
        assert(a1 =~= a2) by {
            assert forall|k: int| 0 <= k < a1.len() implies a1[k] == a2[k] by {
                if k > 0 {
                    assert(a1[k] == a1_[k - 1]);
                    assert(a2[k] == a2_[k - 1]);
                }
            }
        }
    }
}

} // verus!
