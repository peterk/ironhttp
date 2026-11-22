//! Adversarial review of the M2 spec, part 3: the whole request (`spec/request.rs`).
//! An independent proof of the message-boundary property, A17 at the level of the octet
//! stream, the composition "accepted head + decoded body = accepted request", and
//! witnesses about the canonical body serializer.
//! Proof obligations only; no statement of `spec/theorems_m2.rs` is used as a fact.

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
use crate::spec::theorems::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::request::*;
#[allow(unused_imports)]
use crate::spec::theorems_m2::*;
#[allow(unused_imports)]
use crate::spec::sanity_m2::*;
#[allow(unused_imports)]
use super::m1_audit::*;
#[allow(unused_imports)]
use super::m1_unique::*;
#[allow(unused_imports)]
use super::m2_chunked::*;

verus! {

// =================================================================== 1. the boundary

/// Bodies are prefix-free and unambiguous under every framing.
pub proof fn lemma_body_prefix(
    framing: Framing,
    limits: BodyLimits,
    b1: Seq<u8>,
    d1: Seq<u8>,
    t1: Seq<Field>,
    b2: Seq<u8>,
    d2: Seq<u8>,
    t2: Seq<Field>,
)
    requires
        wire_body(framing, limits, b1, d1, t1),
        wire_body(framing, limits, b2, d2, t2),
        b1.is_prefix_of(b2),
    ensures
        b1 == b2,
        d1 == d2,
        t1 == t2,
{
    match framing {
        Framing::NoBody => {
            assert(b1 =~= b2);
            assert(d1 =~= d2);
            assert(t1 =~= t2);
        },
        Framing::ContentLength(n) => {
            assert(b1 =~= b2.subrange(0, b1.len() as int));
            assert(b1 =~= b2);
            assert(t1 =~= t2);
        },
        Framing::Chunked => {
            lemma_chunked_prefix(b1, d1, t1, limits, b2, d2, t2, limits);
        },
        Framing::Invalid => {},
    }
}

/// Two accepted heads that are both prefixes of one octet string are the same octets and
/// the same head (M1 prefix-freeness and unambiguity, proved in the M1 review).
pub proof fn lemma_heads_of_one_stream(s: Seq<u8>, h1: Seq<u8>, m1: RequestHead, h2: Seq<u8>, m2: RequestHead)
    requires
        wire_request_head(h1, m1),
        wire_request_head(h2, m2),
        h1.is_prefix_of(s),
        h2.is_prefix_of(s),
    ensures
        h1 == h2,
        m1 == m2,
{
    audit_theorem_statements_provable();
    assert(h1 =~= s.subrange(0, h1.len() as int));
    assert(h2 =~= s.subrange(0, h2.len() as int));
    if h1.len() <= h2.len() {
        assert(h1 =~= h2.subrange(0, h1.len() as int));
        assert(h1.is_prefix_of(h2));
    } else {
        assert(h2 =~= h1.subrange(0, h2.len() as int));
        assert(h2.is_prefix_of(h1));
    }
    assert(h1 == h2);
    lemma_unambiguous(h1, m1, m2);
}

/// INDEPENDENT PROOF of the message-boundary property (the body of
/// `thm_request_boundary`): an accepted request that is a prefix of an accepted request
/// is that request: same octets, same head, same content, same trailers.
pub proof fn lemma_request_boundary(
    b1: Seq<u8>,
    r1: Request,
    b2: Seq<u8>,
    r2: Request,
    head_limits: Limits,
    limits: BodyLimits,
)
    requires
        wire_request(b1, r1, head_limits, limits),
        wire_request(b2, r2, head_limits, limits),
        b1.is_prefix_of(b2),
    ensures
        b1 == b2,
        r1 == r2,
{
    let (hb1, bb1) = choose|hb: Seq<u8>, bb: Seq<u8>|
        b1 == hb + bb && #[trigger] accepts(hb, r1.head, head_limits) && #[trigger] wire_body(
            request_framing(r1.head, limits),
            limits,
            bb,
            r1.body,
            r1.trailers,
        );
    let (hb2, bb2) = choose|hb: Seq<u8>, bb: Seq<u8>|
        b2 == hb + bb && #[trigger] accepts(hb, r2.head, head_limits) && #[trigger] wire_body(
            request_framing(r2.head, limits),
            limits,
            bb,
            r2.body,
            r2.trailers,
        );
    assert(b1 =~= b2.subrange(0, b1.len() as int));
    assert(hb1 =~= b2.subrange(0, hb1.len() as int)) by {
        assert forall|i: int| 0 <= i < hb1.len() implies hb1[i] == b2[i] by {
            assert(b1[i] == hb1[i]);
            assert(b2.subrange(0, b1.len() as int)[i] == b2[i]);
        }
    }
    assert(hb2 =~= b2.subrange(0, hb2.len() as int));
    lemma_heads_of_one_stream(b2, hb1, r1.head, hb2, r2.head);
    let k = hb1.len() as int;
    assert(bb1 =~= b1.subrange(k, b1.len() as int));
    assert(bb2 =~= b2.subrange(k, b2.len() as int));
    assert(bb1 =~= bb2.subrange(0, bb1.len() as int)) by {
        assert forall|i: int| 0 <= i < bb1.len() implies bb1[i] == bb2[i] by {
            assert(b1[k + i] == bb1[i]);
            assert(b2.subrange(0, b1.len() as int)[k + i] == b2[k + i]);
            assert(b2[k + i] == bb2[i]);
        }
    }
    lemma_body_prefix(request_framing(r1.head, limits), limits, bb1, r1.body, r1.trailers, bb2, r2.body, r2.trailers);
}

/// `thm_request_boundary` is provable from the definitions.
pub proof fn audit_request_boundary_provable()
    ensures
        thm_request_boundary(),
{
    assert forall|b1: Seq<u8>, r1: Request, b2: Seq<u8>, r2: Request, head_limits: Limits, limits: BodyLimits|
        #[trigger] wire_request(b1, r1, head_limits, limits) && #[trigger] wire_request(b2, r2, head_limits, limits)
            && b1.is_prefix_of(b2) implies b1 == b2 && r1 == r2 by {
        lemma_request_boundary(b1, r1, b2, r2, head_limits, limits);
    }
}

/// The stream form: in an octet stream `s` the first accepted request and the place
/// where it ends are unique.
pub proof fn lemma_first_request_unique(
    s: Seq<u8>,
    n1: int,
    r1: Request,
    n2: int,
    r2: Request,
    head_limits: Limits,
    limits: BodyLimits,
)
    requires
        0 <= n1 <= s.len(),
        0 <= n2 <= s.len(),
        wire_request(s.subrange(0, n1), r1, head_limits, limits),
        wire_request(s.subrange(0, n2), r2, head_limits, limits),
    ensures
        n1 == n2,
        r1 == r2,
{
    let a = s.subrange(0, n1);
    let c = s.subrange(0, n2);
    if n1 <= n2 {
        assert(a =~= c.subrange(0, n1));
        lemma_request_boundary(a, r1, c, r2, head_limits, limits);
    } else {
        assert(c =~= a.subrange(0, n2));
        lemma_request_boundary(c, r2, a, r1, head_limits, limits);
    }
}

/// `thm_first_request_unique` (added by the amendment) is provable from the definitions,
/// independently of the implementer's proof.
pub proof fn audit_first_request_unique_provable()
    ensures
        thm_first_request_unique(),
{
    assert forall|s: Seq<u8>, n1: int, r1: Request, n2: int, r2: Request, head_limits: Limits, limits: BodyLimits|
        0 <= n1 <= s.len() && 0 <= n2 <= s.len() && #[trigger] wire_request(
            s.subrange(0, n1),
            r1,
            head_limits,
            limits,
        ) && #[trigger] wire_request(s.subrange(0, n2), r2, head_limits, limits) implies n1 == n2 && r1 == r2 by {
        lemma_first_request_unique(s, n1, r1, n2, r2, head_limits, limits);
    }
}

// =================================================================== 2. A17

/// A17 at the level of the octet stream, for every method and target. Let the stream `s`
/// start with an accepted head `hb` spelling `head`. Then every accepted request at the
/// start of `s` has that head, and:
///  - head without Content-Length and Transfer-Encoding: the request is exactly the head;
///    octet `hb.len()` of the stream is the first octet of the NEXT message;
///  - "Content-Length: k": the request ends exactly k octets after the head, and its
///    content is exactly those k octets;
///  - Invalid framing: there is no accepted request at the start of `s` at all.
pub proof fn lemma_a17_request_end(
    s: Seq<u8>,
    hb: Seq<u8>,
    head: RequestHead,
    n: int,
    r: Request,
    head_limits: Limits,
    limits: BodyLimits,
)
    requires
        accepts(hb, head, head_limits),
        hb.is_prefix_of(s),
        0 <= n <= s.len(),
        wire_request(s.subrange(0, n), r, head_limits, limits),
    ensures
        r.head == head,
        !(request_framing(head, limits) is Invalid),
        request_framing(head, limits) is NoBody ==> n == hb.len() && r.body.len() == 0 && r.trailers.len() == 0,
        forall|k: nat|
            request_framing(head, limits) == Framing::ContentLength(k) ==> n == hb.len() + k && r.body == s.subrange(
                hb.len() as int,
                hb.len() as int + k as int,
            ) && r.trailers.len() == 0,
{
    let b = s.subrange(0, n);
    let (hb1, bb1) = choose|hb1: Seq<u8>, bb1: Seq<u8>|
        b == hb1 + bb1 && #[trigger] accepts(hb1, r.head, head_limits) && #[trigger] wire_body(
            request_framing(r.head, limits),
            limits,
            bb1,
            r.body,
            r.trailers,
        );
    assert(b.len() == hb1.len() + bb1.len());
    assert(b.len() == n);
    assert(hb1 =~= s.subrange(0, hb1.len() as int)) by {
        assert forall|i: int| 0 <= i < hb1.len() implies hb1[i] == s[i] by {
            assert(b[i] == hb1[i]);
            assert(b[i] == s[i]);
        }
    }
    lemma_heads_of_one_stream(s, hb1, r.head, hb, head);
    let k0 = hb.len() as int;
    assert(bb1 =~= s.subrange(k0, n)) by {
        assert forall|i: int| 0 <= i < bb1.len() implies bb1[i] == s[k0 + i] by {
            assert(b[k0 + i] == bb1[i]);
            assert(b[k0 + i] == s[k0 + i]);
        }
    }
}

// =================================================================== 3. composition

/// An accepted head followed by octets that are a body under the head's framing is an
/// accepted request. (The spec has no statement that composes the M1 parser contract,
/// `FramingDecision` and a Done answer of the decoder; this is that statement.)
pub proof fn lemma_head_then_body_is_request(
    hb: Seq<u8>,
    head: RequestHead,
    bb: Seq<u8>,
    body: Seq<u8>,
    trailers: Seq<Field>,
    head_limits: Limits,
    limits: BodyLimits,
)
    requires
        accepts(hb, head, head_limits),
        wire_body(request_framing(head, limits), limits, bb, body, trailers),
    ensures
        wire_request(hb + bb, Request { head, body, trailers }, head_limits, limits),
{
    let r = Request { head, body, trailers };
    assert(accepts(hb, r.head, head_limits) && wire_body(
        request_framing(r.head, limits),
        limits,
        bb,
        r.body,
        r.trailers,
    ));
}

// =================================================================== 4. serializer witnesses

/// WITNESS (finding m-3): `serialize_body` under `ContentLength(n)` emits the pieces
/// verbatim whatever their total length is. Six octets under ContentLength(5) are not a
/// body of that framing, for any content. Still true of the spec fn after the amendment;
/// it is why `body_parts_fit` (premise of `thm_serialize_body_correct`, D-042) requires
/// "total length of the pieces = n", and these pieces do not fit.
pub proof fn witness_serialize_cl_length_mismatch()
    ensures
        serialize_body(Framing::ContentLength(5), seq![s_hello() + seq![b'X']], Seq::empty()).len() == 6,
        forall|body: Seq<u8>, t: Seq<Field>|
            !wire_body(
                Framing::ContentLength(5),
                lim(),
                serialize_body(Framing::ContentLength(5), seq![s_hello() + seq![b'X']], Seq::empty()),
                body,
                t,
            ),
        !body_parts_fit(Framing::ContentLength(5), lim(), seq![s_hello() + seq![b'X']], Seq::empty()),
{
    let p = seq![s_hello() + seq![b'X']];
    assert(p.drop_first().len() == 0);
    assert(concat(p.drop_first()).len() == 0);
    assert(concat(p) =~= s_hello() + seq![b'X']);
}

/// WITNESS (finding m-3): `serialize_last_chunk` on a trailer that is not a `valid_field`
/// emits octets of which a proper prefix is already a complete chunked body. With the
/// trailer ("a", CR LF CR LF "X") the output is  0 CRLF a: SP CRLF CRLF X CRLF CRLF ;
/// its first 9 octets are a chunked body with the trailer ("a", ""), and "X CRLF CRLF"
/// is left over as the start of the next message. Same defect as M1 review M-2. Still true
/// of the spec fn after the amendment; it is why `BodySerializer::serialize_last_chunk_exec`
/// requires `valid_field` of every trailer and why `body_parts_fit` requires
/// `trailers_fit` (D-042): this trailer does not fit.
pub proof fn witness_serialize_trailer_injection()
    ensures
        serialize_last_chunk(seq![Field { name: seq![b'a'], value: seq![CR, LF, CR, LF, b'X'] }]) == seq![
            b'0', CR, LF, b'a', b':', SP, CR, LF, CR, LF, b'X', CR, LF, CR, LF,
        ],
        wire_chunked_body(
            seq![b'0', CR, LF, b'a', b':', SP, CR, LF, CR, LF],
            Seq::empty(),
            seq![Field { name: seq![b'a'], value: Seq::empty() }],
            lim(),
        ),
        !body_parts_fit(
            Framing::Chunked,
            lim(),
            Seq::<Seq<u8>>::empty(),
            seq![Field { name: seq![b'a'], value: seq![CR, LF, CR, LF, b'X'] }],
        ),
{
    let bad = Field { name: seq![b'a'], value: seq![CR, LF, CR, LF, b'X'] };
    assert(bad.value[0] == CR && !is_field_vchar(CR));
    assert(seq![bad][0] == bad);
    let ts = seq![bad];
    assert(ts.drop_first().len() == 0);
    assert(serialize_fields(ts.drop_first()).len() == 0);
    assert(serialize_fields(ts) =~= seq![b'a', b':', SP, CR, LF, CR, LF, b'X', CR, LF]);
    assert(serialize_last_chunk(ts) =~= seq![
        b'0', CR, LF, b'a', b':', SP, CR, LF, CR, LF, b'X', CR, LF, CR, LF,
    ]);
    let name = seq![b'a'];
    let e = Seq::<u8>::empty();
    let f = Field { name, value: e };
    assert(is_token(name)) by {
        assert(name.len() == 1 && is_tchar(name[0]));
    }
    lemma_field_line_intro(name, seq![SP], e, e);
    let line = name + seq![COLON] + seq![SP] + e + e;
    let nof = Seq::<Field>::empty();
    assert(wire_field_lines(e, nof));
    lemma_field_lines_cons(line, f, e, nof);
    let tb = line + crlf() + e;
    let t = seq![f] + nof;
    assert(t =~= seq![f]);
    let chunks = Seq::<Seq<u8>>::empty();
    let b = seq![b'0', CR, LF, b'a', b':', SP, CR, LF, CR, LF];
    assert(wire_chunks(e, chunks));
    assert(concat(chunks) =~= e);
    assert(b =~= e + last_chunk() + tb + crlf());
    assert(b == e + last_chunk() + tb + crlf() && wire_chunks(e, chunks) && wire_field_lines(tb, t));
    assert(tb.len() == 5);
    assert(wire_chunked_body(b, e, t, lim()));
}

} // verus!
