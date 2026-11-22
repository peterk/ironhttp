//! M3: message boundaries of streams of requests, also between readings under DIFFERENT
//! limits. Limits only restrict acceptance; they never move a boundary.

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
use crate::spec::contract::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::request::*;
#[allow(unused_imports)]
use crate::spec::stream::*;
#[allow(unused_imports)]
use crate::proofs::head::*;

verus! {

/// A request without head limits: a head followed by its body.
pub open spec fn loose_request(b: Seq<u8>, r: Request, bl: BodyLimits) -> bool {
    exists|hb: Seq<u8>, bb: Seq<u8>|
        b == hb + bb && #[trigger] wire_request_head(hb, r.head) && #[trigger] wire_body(
            request_framing(r.head, bl),
            bl,
            bb,
            r.body,
            r.trailers,
        )
}

/// A stream of requests without head limits.
pub open spec fn loose_messages(s: Seq<u8>, bs: Seq<Seq<u8>>, reqs: Seq<Request>, bl: BodyLimits) -> bool {
    &&& bs.len() == reqs.len()
    &&& s == concat(bs)
    &&& forall|i: int| 0 <= i < bs.len() ==> #[trigger] loose_request(bs[i], reqs[i], bl)
}

pub proof fn lemma_wire_loose(b: Seq<u8>, r: Request, hl: Limits, bl: BodyLimits)
    requires
        wire_request(b, r, hl, bl),
    ensures
        loose_request(b, r, bl),
{
    let (hb, bb) = choose|hb: Seq<u8>, bb: Seq<u8>|
        b == hb + bb && #[trigger] accepts(hb, r.head, hl) && #[trigger] wire_body(
            request_framing(r.head, bl),
            bl,
            bb,
            r.body,
            r.trailers,
        );
    assert(wire_request_head(hb, r.head));
}

pub proof fn lemma_wire_messages_loose(s: Seq<u8>, bs: Seq<Seq<u8>>, reqs: Seq<Request>, hl: Limits, bl: BodyLimits)
    requires
        wire_messages(s, bs, reqs, hl, bl),
    ensures
        loose_messages(s, bs, reqs, bl),
{
    assert forall|i: int| 0 <= i < bs.len() implies #[trigger] loose_request(bs[i], reqs[i], bl) by {
        lemma_wire_loose(bs[i], reqs[i], hl, bl);
    }
}

/// The larger of two body limits, field by field.
pub open spec fn max_bl(a: BodyLimits, b: BodyLimits) -> BodyLimits {
    BodyLimits {
        max_content_length: if a.max_content_length >= b.max_content_length {
            a.max_content_length
        } else {
            b.max_content_length
        },
        max_trailer_len: if a.max_trailer_len >= b.max_trailer_len {
            a.max_trailer_len
        } else {
            b.max_trailer_len
        },
        max_trailer_fields: if a.max_trailer_fields >= b.max_trailer_fields {
            a.max_trailer_fields
        } else {
            b.max_trailer_fields
        },
    }
}

pub open spec fn bl_le(a: BodyLimits, b: BodyLimits) -> bool {
    a.max_content_length <= b.max_content_length && a.max_trailer_len <= b.max_trailer_len && a.max_trailer_fields
        <= b.max_trailer_fields
}

/// A framing that is not Invalid stays the same under larger limits.
pub proof fn lemma_framing_mono(h: RequestHead, a: BodyLimits, b: BodyLimits)
    requires
        !(request_framing(h, a) is Invalid),
        a.max_content_length <= b.max_content_length,
    ensures
        request_framing(h, b) == request_framing(h, a),
{
}

/// A body stays a body under larger limits.
pub proof fn lemma_body_mono(f: Framing, a: BodyLimits, b: BodyLimits, bb: Seq<u8>, d: Seq<u8>, t: Seq<Field>)
    requires
        wire_body(f, a, bb, d, t),
        bl_le(a, b),
    ensures
        wire_body(f, b, bb, d, t),
{
    if f is Chunked {
        let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
            bb == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
                tb,
                t,
            ) && d == concat(chunks) && d.len() <= a.max_content_length && tb.len() + 2 <= a.max_trailer_len
                && t.len() <= a.max_trailer_fields;
        assert(wire_chunked_body(bb, d, t, b));
    }
}

/// A loose request under limits `a` is one under larger limits `b`.
pub proof fn lemma_loose_mono(x: Seq<u8>, r: Request, a: BodyLimits, b: BodyLimits)
    requires
        loose_request(x, r, a),
        bl_le(a, b),
    ensures
        loose_request(x, r, b),
{
    let (hb, bb) = choose|hb: Seq<u8>, bb: Seq<u8>|
        x == hb + bb && #[trigger] wire_request_head(hb, r.head) && #[trigger] wire_body(
            request_framing(r.head, a),
            a,
            bb,
            r.body,
            r.trailers,
        );
    lemma_framing_mono(r.head, a, b);
    lemma_body_mono(request_framing(r.head, a), a, b, bb, r.body, r.trailers);
}

/// A request is not empty.
pub proof fn lemma_loose_nonempty(x: Seq<u8>, r: Request, bl: BodyLimits)
    requires
        loose_request(x, r, bl),
    ensures
        x.len() >= 1,
{
    let (hb, bb) = choose|hb: Seq<u8>, bb: Seq<u8>|
        x == hb + bb && #[trigger] wire_request_head(hb, r.head) && #[trigger] wire_body(
            request_framing(r.head, bl),
            bl,
            bb,
            r.body,
            r.trailers,
        );
    lemma_head_shape(hb, r.head);
}

/// Request boundary, under two different body limits (and no head limits at all).
pub proof fn lemma_boundary2(x1: Seq<u8>, r1: Request, a: BodyLimits, x2: Seq<u8>, r2: Request, b: BodyLimits)
    requires
        loose_request(x1, r1, a),
        loose_request(x2, r2, b),
        x1.is_prefix_of(x2),
    ensures
        x1 == x2,
        r1 == r2,
{
    let m = max_bl(a, b);
    lemma_loose_mono(x1, r1, a, m);
    lemma_loose_mono(x2, r2, b, m);
    let (hb1, bb1) = choose|hb: Seq<u8>, bb: Seq<u8>|
        x1 == hb + bb && #[trigger] wire_request_head(hb, r1.head) && #[trigger] wire_body(
            request_framing(r1.head, m),
            m,
            bb,
            r1.body,
            r1.trailers,
        );
    let (hb2, bb2) = choose|hb: Seq<u8>, bb: Seq<u8>|
        x2 == hb + bb && #[trigger] wire_request_head(hb, r2.head) && #[trigger] wire_body(
            request_framing(r2.head, m),
            m,
            bb,
            r2.body,
            r2.trailers,
        );
    assert forall|k: int| 0 <= k < x1.len() implies x1[k] == x2[k] by {
        assert(x2.subrange(0, x1.len() as int)[k] == x2[k]);
    }
    crate::theorems::prove_thm_prefix_free();
    if hb1.len() <= hb2.len() {
        assert(hb1 =~= hb2.subrange(0, hb1.len() as int)) by {
            assert forall|k: int| 0 <= k < hb1.len() implies hb1[k] == hb2[k] by {
                assert(hb1[k] == x1[k]);
                assert(hb2[k] == x2[k]);
            }
        }
        assert(hb1.is_prefix_of(hb2));
    } else {
        assert(hb2 =~= hb1.subrange(0, hb2.len() as int)) by {
            assert forall|k: int| 0 <= k < hb2.len() implies hb2[k] == hb1[k] by {
                assert(hb1[k] == x1[k]);
                assert(hb2[k] == x2[k]);
            }
        }
        assert(hb2.is_prefix_of(hb1));
    }
    assert(hb1 == hb2);
    lemma_head_unique(hb1, r1.head, r2.head);
    let h = hb1.len() as int;
    assert(bb1 =~= bb2.subrange(0, bb1.len() as int)) by {
        assert forall|k: int| 0 <= k < bb1.len() implies bb1[k] == bb2[k] by {
            assert(bb1[k] == x1[h + k]);
            assert(bb2[k] == x2[h + k]);
        }
    }
    assert(bb1.is_prefix_of(bb2));
    crate::theorems_m2::lemma_wire_body_unique(
        request_framing(r1.head, m),
        m,
        bb1,
        r1.body,
        r1.trailers,
        bb2,
        r2.body,
        r2.trailers,
    );
    assert(x1 =~= x2);
}

pub proof fn lemma_concat_cons(bs: Seq<Seq<u8>>)
    requires
        bs.len() >= 1,
    ensures
        concat(bs) == bs[0] + concat(bs.drop_first()),
{
}

/// Two loose streams, the first a prefix of the second: the same first messages.
pub proof fn lemma_stream_prefix2(
    s1: Seq<u8>,
    bs1: Seq<Seq<u8>>,
    a: Seq<Request>,
    bl1: BodyLimits,
    s2: Seq<u8>,
    bs2: Seq<Seq<u8>>,
    b: Seq<Request>,
    bl2: BodyLimits,
)
    requires
        loose_messages(s1, bs1, a, bl1),
        loose_messages(s2, bs2, b, bl2),
        s1.is_prefix_of(s2),
    ensures
        bs1.len() <= bs2.len(),
        bs1 == bs2.subrange(0, bs1.len() as int),
        a == b.subrange(0, a.len() as int),
    decreases bs1.len(),
{
    if bs1.len() == 0 {
        assert(bs1 =~= bs2.subrange(0, 0));
        assert(a =~= b.subrange(0, 0));
    } else {
        lemma_loose_nonempty(bs1[0], a[0], bl1);
        lemma_concat_cons(bs1);
        if bs2.len() == 0 {
            assert(s2.len() == 0);
            assert(false);
        }
        lemma_concat_cons(bs2);
        let x1 = bs1[0];
        let x2 = bs2[0];
        // both are prefixes of s2
        if x1.len() <= x2.len() {
            assert(x1 =~= x2.subrange(0, x1.len() as int)) by {
                assert forall|k: int| 0 <= k < x1.len() implies x1[k] == x2[k] by {
                    assert(s1[k] == x1[k]);
                    assert(s2.subrange(0, s1.len() as int)[k] == s2[k]);
                    assert(s2[k] == x2[k]);
                }
            }
            lemma_boundary2(x1, a[0], bl1, x2, b[0], bl2);
        } else {
            assert(x2 =~= x1.subrange(0, x2.len() as int)) by {
                assert forall|k: int| 0 <= k < x2.len() implies x1[k] == x2[k] by {
                    assert(s1[k] == x1[k]);
                    assert(s2.subrange(0, s1.len() as int)[k] == s2[k]);
                    assert(s2[k] == x2[k]);
                }
            }
            lemma_boundary2(x2, b[0], bl2, x1, a[0], bl1);
        }
        let n = x1.len() as int;
        let t1 = concat(bs1.drop_first());
        let t2 = concat(bs2.drop_first());
        assert(t1 =~= s1.subrange(n, s1.len() as int));
        assert(t2 =~= s2.subrange(n, s2.len() as int));
        assert(t1 =~= t2.subrange(0, t1.len() as int)) by {
            assert forall|k: int| 0 <= k < t1.len() implies t1[k] == t2[k] by {
                assert(t1[k] == s1[n + k]);
                assert(t2[k] == s2[n + k]);
                assert(s2.subrange(0, s1.len() as int)[n + k] == s2[n + k]);
            }
        }
        let r1 = bs1.drop_first();
        let r2 = bs2.drop_first();
        assert forall|i: int| 0 <= i < r1.len() implies #[trigger] loose_request(r1[i], a.drop_first()[i], bl1) by {
            assert(r1[i] == bs1[i + 1]);
            assert(a.drop_first()[i] == a[i + 1]);
        }
        assert forall|i: int| 0 <= i < r2.len() implies #[trigger] loose_request(r2[i], b.drop_first()[i], bl2) by {
            assert(r2[i] == bs2[i + 1]);
            assert(b.drop_first()[i] == b[i + 1]);
        }
        lemma_stream_prefix2(t1, r1, a.drop_first(), bl1, t2, r2, b.drop_first(), bl2);
        assert(bs1 =~= bs2.subrange(0, bs1.len() as int)) by {
            assert forall|i: int| 0 <= i < bs1.len() implies bs1[i] == bs2[i] by {
                if i > 0 {
                    assert(bs1[i] == r1[i - 1]);
                    assert(bs2[i] == r2[i - 1]);
                    assert(r2.subrange(0, r1.len() as int)[i - 1] == r2[i - 1]);
                }
            }
        }
        assert(a =~= b.subrange(0, a.len() as int)) by {
            assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                if i > 0 {
                    assert(a[i] == a.drop_first()[i - 1]);
                    assert(b[i] == b.drop_first()[i - 1]);
                    assert(b.drop_first().subrange(0, a.len() - 1)[i - 1] == b.drop_first()[i - 1]);
                }
            }
        }
    }
}

/// Two loose streams of the same octets: the same messages.
pub proof fn lemma_stream_unique2(
    s: Seq<u8>,
    bs1: Seq<Seq<u8>>,
    a: Seq<Request>,
    bl1: BodyLimits,
    bs2: Seq<Seq<u8>>,
    b: Seq<Request>,
    bl2: BodyLimits,
)
    requires
        loose_messages(s, bs1, a, bl1),
        loose_messages(s, bs2, b, bl2),
    ensures
        bs1 == bs2,
        a == b,
{
    assert(s.is_prefix_of(s)) by {
        assert(s.subrange(0, s.len() as int) =~= s);
    }
    lemma_stream_prefix2(s, bs1, a, bl1, s, bs2, b, bl2);
    lemma_stream_prefix2(s, bs2, b, bl2, s, bs1, a, bl1);
    assert(bs1 =~= bs2);
    assert(a =~= b);
}

} // verus!
