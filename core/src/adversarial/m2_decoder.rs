//! Adversarial review of the M2 spec, part 4: the decoder contract
//! (`spec/body_contract.rs`). Which degenerate decoders the contract excludes, and which
//! it admits (witnesses).
//! Proof obligations only; no statement of `spec/theorems_m2.rs` is used as a fact.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::request::*;
#[allow(unused_imports)]
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use crate::spec::theorems_m2::*;
#[allow(unused_imports)]
use crate::spec::sanity_m2::*;
#[allow(unused_imports)]
use crate::parse::types::*;
#[allow(unused_imports)]
use super::m2_chunked::*;
#[allow(unused_imports)]
use super::m2_request::*;

verus! {

/// The octets seen so far can no longer become a body: no extension has a complete body
/// as a prefix.
pub open spec fn doomed(framing: Framing, limits: BodyLimits, seen: Seq<u8>) -> bool {
    forall|ext: Seq<u8>| !#[trigger] has_complete_body_prefix(framing, limits, seen + ext)
}

// =================================================================== 1. what is excluded

/// The body of `thm_decode_done_unique`: when Done satisfies the contract, Reject does
/// not, and any other Done is the same answer.
pub proof fn lemma_done_unique(
    framing: Framing,
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    o1: StepOutcome,
    o2: StepOutcome,
)
    requires
        decode_step_contract(framing, limits, pre, input, o1),
        decode_step_contract(framing, limits, pre, input, o2),
        o1.status is Done,
    ensures
        !(o2.status is Reject),
        o2.status is Done ==> o1 == o2,
{
    let p1 = advance(pre, input, o1);
    let c1 = o1.consumed as int;
    let s = pre.consumed + input;
    let k = pre.consumed.len() as int;
    let tr1 = o1.status->Done_trailers;
    assert(p1.consumed =~= s.subrange(0, k + c1));
    if o2.status is Reject {
        let e = Seq::<u8>::empty();
        assert(pre.consumed + input + e =~= s);
        assert(wire_body(framing, limits, s.subrange(0, k + c1), p1.data, tr1));
        assert(has_complete_body_prefix(framing, limits, s));
    }
    if o2.status is Done {
        let p2 = advance(pre, input, o2);
        let c2 = o2.consumed as int;
        let tr2 = o2.status->Done_trailers;
        assert(p2.consumed =~= s.subrange(0, k + c2));
        if c1 <= c2 {
            assert(p1.consumed =~= p2.consumed.subrange(0, k + c1));
            lemma_body_prefix(framing, limits, p1.consumed, p1.data, tr1, p2.consumed, p2.data, tr2);
        } else {
            assert(p2.consumed =~= p1.consumed.subrange(0, k + c2));
            lemma_body_prefix(framing, limits, p2.consumed, p2.data, tr2, p1.consumed, p1.data, tr1);
        }
        assert(p1.consumed.len() == p2.consumed.len());
        assert(c1 == c2);
        let dl = pre.data.len() as int;
        assert(o1.data =~= p1.data.subrange(dl, p1.data.len() as int));
        assert(o2.data =~= p2.data.subrange(dl, p2.data.len() as int));
    }
}

/// `thm_decode_done_unique` is provable from the definitions.
pub proof fn audit_decode_done_unique_provable()
    ensures
        thm_decode_done_unique(),
{
    assert forall|framing: Framing, limits: BodyLimits, pre: BodyProgress, input: Seq<u8>, o1: StepOutcome, o2: StepOutcome|
        #[trigger] decode_step_contract(framing, limits, pre, input, o1) && #[trigger] decode_step_contract(
            framing,
            limits,
            pre,
            input,
            o2,
        ) && o1.status is Done implies !(o2.status is Reject) && (o2.status is Done ==> o1 == o2) by {
        lemma_done_unique(framing, limits, pre, input, o1, o2);
    }
}

/// EXCLUDED: the decoder that always waits. A step that consumes nothing may not answer
/// NeedMore when a complete body is already in what it was shown, nor when the input has
/// reached `max_trailer_len`.
pub proof fn audit_idle_decoder_excluded(
    framing: Framing,
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    x: Seq<u8>,
)
    requires
        has_complete_body_prefix(framing, limits, pre.consumed + input) || input.len() >= limits.max_trailer_len,
    ensures
        !decode_step_contract(
            framing,
            limits,
            pre,
            input,
            StepOutcome { consumed: 0, data: x, status: StepStatusView::NeedMore },
        ),
{
}

/// EXCLUDED: a spurious Reject. While some extension of what was seen is still a body,
/// Reject violates the contract.
pub proof fn audit_spurious_reject_excluded(
    framing: Framing,
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    ext: Seq<u8>,
    o: StepOutcome,
)
    requires
        has_complete_body_prefix(framing, limits, pre.consumed + input + ext),
        o.status is Reject,
    ensures
        !decode_step_contract(framing, limits, pre, input, o),
{
}

/// EXCLUDED: the decoder that always rejects. A fresh decoder (any framing but Invalid,
/// any well-formed limits) shown no octets may not answer Reject; and for NoBody and
/// ContentLength(0) it may not answer NeedMore either: Done at once is the only answer.
pub proof fn audit_fresh_decoder(framing: Framing, limits: BodyLimits, o: StepOutcome)
    requires
        !(framing is Invalid),
        body_limits_wf(limits),
        decode_step_contract(framing, limits, progress_start(), Seq::empty(), o),
    ensures
        !(o.status is Reject),
        framing is NoBody || framing == Framing::ContentLength(0) ==> o.status is Done && o.consumed == 0
            && o.data.len() == 0,
{
    let e = Seq::<u8>::empty();
    let pre = progress_start();
    let ext: Seq<u8> = match framing {
        Framing::NoBody => e,
        Framing::ContentLength(n) => Seq::new(n, |i: int| 0u8),
        _ => seq![b'0', 13u8, 10u8, 13u8, 10u8],
    };
    let s = pre.consumed + e + ext;
    assert(s =~= ext);
    assert(s.subrange(0, s.len() as int) =~= ext);
    match framing {
        Framing::NoBody => {
            assert(wire_body(framing, limits, s.subrange(0, s.len() as int), e, Seq::<Field>::empty()));
        },
        Framing::ContentLength(n) => {
            assert(wire_body(framing, limits, s.subrange(0, s.len() as int), ext, Seq::<Field>::empty()));
        },
        _ => {
            pos_min_chunked_body(limits);
            assert(wire_body(framing, limits, s.subrange(0, s.len() as int), e, Seq::<Field>::empty()));
        },
    }
    assert(has_complete_body_prefix(framing, limits, pre.consumed + e + ext));
    if framing is NoBody || framing == Framing::ContentLength(0) {
        let post = advance(pre, e, o);
        assert(post.consumed =~= e);
        assert(pre.consumed + e =~= e);
        assert(e.subrange(0, 0) =~= e);
        assert(wire_body(framing, limits, e.subrange(0, 0), e, Seq::<Field>::empty()));
        assert(has_complete_body_prefix(framing, limits, e));
        assert(o.status is Done);
        assert(post.data =~= o.data);
    }
}

/// EXCLUDED: Done at the wrong place. If Done with `c` consumed octets satisfies the
/// contract, then no other cut `c2` of the input ends a body: not earlier, not later.
pub proof fn audit_done_is_exact(
    framing: Framing,
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    o: StepOutcome,
    c2: int,
    body: Seq<u8>,
    t: Seq<Field>,
)
    requires
        decode_step_contract(framing, limits, pre, input, o),
        o.status is Done,
        0 <= c2 <= input.len(),
        wire_body(framing, limits, pre.consumed + input.subrange(0, c2), body, t),
    ensures
        c2 == o.consumed,
{
    let p1 = advance(pre, input, o);
    let p2 = pre.consumed + input.subrange(0, c2);
    let c1 = o.consumed as int;
    let k = pre.consumed.len() as int;
    let tr1 = o.status->Done_trailers;
    if c1 <= c2 {
        assert(p1.consumed =~= p2.subrange(0, k + c1));
        lemma_body_prefix(framing, limits, p1.consumed, p1.data, tr1, p2, body, t);
    } else {
        assert(p2 =~= p1.consumed.subrange(0, k + c2));
        lemma_body_prefix(framing, limits, p2, body, t, p1.consumed, p1.data, tr1);
    }
    assert(p1.consumed.len() == p2.len());
}

/// On doomed input Done is impossible and Reject satisfies the contract: Reject is the
/// only final answer. (Since D-040 a consuming NeedMore is excluded too: see section 2.)
pub proof fn lemma_doomed_reject_only(
    framing: Framing,
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    o: StepOutcome,
)
    requires
        doomed(framing, limits, pre.consumed + input),
    ensures
        decode_step_contract(
            framing,
            limits,
            pre,
            input,
            StepOutcome { consumed: 0, data: Seq::empty(), status: StepStatusView::Reject },
        ),
        decode_step_contract(framing, limits, pre, input, o) ==> !(o.status is Done),
{
    let s = pre.consumed + input;
    if decode_step_contract(framing, limits, pre, input, o) && o.status is Done {
        let p1 = advance(pre, input, o);
        let e = Seq::<u8>::empty();
        assert(s + e =~= s);
        assert(p1.consumed =~= s.subrange(0, (pre.consumed.len() + o.consumed) as int));
        assert(has_complete_body_prefix(framing, limits, s + e));
    }
}

// =================================================================== 2. M-1 closed (D-040)

/// CLOSED (finding M-1, general form). The amended NeedMore clause requires
/// `can_still_complete` of the consumed octets: a NeedMore step that satisfies the
/// contract leaves the history viable (not doomed), and the data handed out so far is
/// the start of the content of a real, accepted body that starts with the consumed octets.
pub proof fn closed_m1_needmore_implies_viable(
    framing: Framing,
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    o: StepOutcome,
)
    requires
        o.status is NeedMore,
        decode_step_contract(framing, limits, pre, input, o),
    ensures
        can_still_complete(framing, limits, advance(pre, input, o).consumed),
        !doomed(framing, limits, advance(pre, input, o).consumed),
        exists|b: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>|
            #[trigger] wire_body(framing, limits, b, body, trailers) && advance(pre, input, o).consumed.is_prefix_of(b)
                && advance(pre, input, o).data.is_prefix_of(body),
{
    let post = advance(pre, input, o);
    let c = post.consumed;
    let ext = choose|ext: Seq<u8>| #[trigger] has_complete_body_prefix(framing, limits, c + ext);
    let s = c + ext;
    let (n, body, trailers) = choose|n: int, body: Seq<u8>, trailers: Seq<Field>|
        0 <= n <= s.len() && #[trigger] wire_body(framing, limits, s.subrange(0, n), body, trailers);
    let b = s.subrange(0, n);
    if n < c.len() {
        assert(c.subrange(0, n) =~= b);
        assert(has_complete_body_prefix(framing, limits, c));
    }
    assert(n >= c.len());
    let e2 = ext.subrange(0, n - c.len());
    assert(c + e2 =~= b);
    assert(c.is_prefix_of(b));
    assert(post.data.is_prefix_of(body));
}

/// Corollary for chunked framing: the data handed out by NeedMore steps never exceeds
/// `max_content_length` (the scenario of `witness_content_limit_not_enforced` is excluded
/// in general).
pub proof fn closed_m1_needmore_data_bounded(
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    o: StepOutcome,
)
    requires
        o.status is NeedMore,
        decode_step_contract(Framing::Chunked, limits, pre, input, o),
    ensures
        advance(pre, input, o).data.len() <= limits.max_content_length,
{
    closed_m1_needmore_implies_viable(Framing::Chunked, limits, pre, input, o);
    let post = advance(pre, input, o);
    let (b, body, trailers) = choose|b: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>|
        #[trigger] wire_body(Framing::Chunked, limits, b, body, trailers) && post.consumed.is_prefix_of(b)
            && post.data.is_prefix_of(body);
}

/// CLOSED (finding M-1, general form; was `witness_doomed_step_unconstrained`). Once the
/// octets consumed would be doomed, a step that consumes them may no longer answer
/// NeedMore, whatever data `x` it hands out; Reject is then the only final answer
/// (`lemma_doomed_reject_only`).
pub proof fn closed_doomed_step_excluded(
    framing: Framing,
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    c: nat,
    x: Seq<u8>,
)
    requires
        1 <= c <= input.len(),
        doomed(framing, limits, pre.consumed + input.subrange(0, c as int)),
    ensures
        !decode_step_contract(
            framing,
            limits,
            pre,
            input,
            StepOutcome { consumed: c, data: x, status: StepStatusView::NeedMore },
        ),
{
    let o = StepOutcome { consumed: c, data: x, status: StepStatusView::NeedMore };
    if decode_step_contract(framing, limits, pre, input, o) {
        closed_m1_needmore_implies_viable(framing, limits, pre, input, o);
        assert(advance(pre, input, o).consumed == pre.consumed + input.subrange(0, c as int));
    }
}

/// "5;" (a chunk-size followed by a chunk extension) is doomed under every limits.
pub proof fn lemma_five_semicolon_doomed(limits: BodyLimits)
    ensures
        doomed(Framing::Chunked, limits, seq![b'5', b';']),
{
    let lit = seq![b'5', b';'];
    assert forall|ext: Seq<u8>| !#[trigger] has_complete_body_prefix(Framing::Chunked, limits, lit + ext) by {
        let s = lit + ext;
        assert forall|n: int, body: Seq<u8>, trailers: Seq<Field>| 0 <= n <= s.len() implies !#[trigger] wire_body(
            Framing::Chunked,
            limits,
            s.subrange(0, n),
            body,
            trailers,
        ) by {
            let b = s.subrange(0, n);
            if wire_chunked_body(b, body, trailers, limits) {
                lemma_body_ends_crlf(b, body, trailers, limits);
                assert(b[0] == lit[0]);
                assert(b[1] == lit[1]);
                lemma_body_step(b, body, trailers, limits, 1);
            }
        }
    }
}

/// CLOSED (finding M-1, concrete; notes U5; was `witness_u5_arbitrary_data`). Chunked,
/// fresh decoder, input "5;": the step "consumed 2, NeedMore, data = x" no longer satisfies
/// the contract, for any octet string x; Reject does.
pub proof fn closed_u5_arbitrary_data(x: Seq<u8>)
    ensures
        !decode_step_contract(
            Framing::Chunked,
            lim(),
            progress_start(),
            seq![b'5', b';'],
            StepOutcome { consumed: 2, data: x, status: StepStatusView::NeedMore },
        ),
        decode_step_contract(
            Framing::Chunked,
            lim(),
            progress_start(),
            seq![b'5', b';'],
            StepOutcome { consumed: 0, data: Seq::empty(), status: StepStatusView::Reject },
        ),
{
    let input = seq![b'5', b';'];
    lemma_five_semicolon_doomed(lim());
    assert(progress_start().consumed + input.subrange(0, 2) =~= input);
    assert(progress_start().consumed + input =~= input);
    closed_doomed_step_excluded(Framing::Chunked, lim(), progress_start(), input, 2, x);
    lemma_doomed_reject_only(
        Framing::Chunked,
        lim(),
        progress_start(),
        input,
        StepOutcome { consumed: 2, data: x, status: StepStatusView::NeedMore },
    );
}

/// Limits with a content limit of 9 octets.
pub open spec fn lim9() -> BodyLimits {
    BodyLimits { max_content_length: 9, max_trailer_len: 100, max_trailer_fields: 10 }
}

/// CLOSED (finding M-1, concrete; was `witness_content_limit_not_enforced`):
/// `max_content_length` is now enforced on the data a decoder hands out. Content limit 9,
/// input  a CRLF 0123456789 CRLF  (one chunk of ten octets): the step "consumed all 15
/// octets, NeedMore, data = the ten octets" no longer satisfies the contract.
pub proof fn closed_content_limit_enforced()
    ensures
        !decode_step_contract(
            Framing::Chunked,
            lim9(),
            progress_start(),
            seq![b'a', 13u8, 10u8] + seq![b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9', 13u8, 10u8],
            StepOutcome {
                consumed: 15,
                data: seq![b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9'],
                status: StepStatusView::NeedMore,
            },
        ),
{
    let input = seq![b'a', 13u8, 10u8] + seq![b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9', 13u8, 10u8];
    let o = StepOutcome {
        consumed: 15,
        data: seq![b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9'],
        status: StepStatusView::NeedMore,
    };
    if decode_step_contract(Framing::Chunked, lim9(), progress_start(), input, o) {
        closed_m1_needmore_data_bounded(lim9(), progress_start(), input, o);
        assert(advance(progress_start(), input, o).data =~= o.data);
    }
}

/// WITNESS (finding m-1): the contract alone does not keep a decoder from withholding
/// content. ContentLength(5), fresh decoder, input "hel": "consumed 3, NeedMore, no data"
/// satisfies the contract.
pub proof fn witness_withholding_step_allowed()
    ensures
        decode_step_contract(
            Framing::ContentLength(5),
            lim(),
            progress_start(),
            seq![b'h', b'e', b'l'],
            StepOutcome { consumed: 3, data: Seq::empty(), status: StepStatusView::NeedMore },
        ),
{
    let input = seq![b'h', b'e', b'l'];
    let o = StepOutcome { consumed: 3, data: Seq::<u8>::empty(), status: StepStatusView::NeedMore };
    let post = advance(progress_start(), input, o);
    assert(post.consumed =~= input);
    assert(post.data =~= Seq::<u8>::empty());
    assert forall|ext: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>| #[trigger]
        wire_body(Framing::ContentLength(5), lim(), post.consumed + ext, body, trailers) implies post.data.is_prefix_of(
        body,
    ) by {
        assert(post.data =~= body.subrange(0, 0));
    }    let ext = seq![b'l', b'o'];
    let w = post.consumed + ext;
    assert(w.subrange(0, 5) =~= w);
    assert(wire_body(Framing::ContentLength(5), lim(), w.subrange(0, 5), w, Seq::<Field>::empty()));
    assert(has_complete_body_prefix(Framing::ContentLength(5), lim(), w));
}

/// ... but an exec decoder that withholds runs into a state with no permitted answer,
/// because `StepResult::wf` makes the data of a step a stretch of that step's consumed
/// input (zero-copy). ContentLength(n), one octet missing, less data handed out than
/// octets consumed, at least one octet offered: no `StepResult` satisfies
/// `decode_step_ok`. So a verified implementation cannot withhold; the guarantee rests on
/// `wf`, not on `decode_step_contract`.
pub proof fn audit_withholding_decoder_gets_stuck(
    n: nat,
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    r: StepResult,
)
    requires
        pre.consumed.len() + 1 == n,
        pre.data.len() < pre.consumed.len(),
        input.len() >= 1,
    ensures
        !decode_step_ok(Framing::ContentLength(n), limits, pre, input, r),
{
    let framing = Framing::ContentLength(n);
    let o = r.view(input);
    let s = pre.consumed + input;
    let e = Seq::<u8>::empty();
    let whole = s.subrange(0, n as int);
    assert(wire_body(framing, limits, whole, whole, Seq::<Field>::empty()));
    assert(has_complete_body_prefix(framing, limits, s));
    assert(s + e =~= s);
    if decode_step_ok(framing, limits, pre, input, r) {
        let post = advance(pre, input, o);
        match o.status {
            StepStatusView::Done { trailers } => {
                assert(post.consumed.len() == n);
                assert(o.consumed == 1);
                assert(o.data.len() <= 1);
                assert(post.data.len() == pre.data.len() + o.data.len());
            },
            StepStatusView::NeedMore => {
                if o.consumed >= 1 {
                    let pc = post.consumed;
                    assert(pc.subrange(0, n as int) =~= whole);
                    assert(wire_body(framing, limits, pc.subrange(0, n as int), whole, Seq::<Field>::empty()));
                    assert(has_complete_body_prefix(framing, limits, pc));
                }
            },
            StepStatusView::Reject => {
                assert(!has_complete_body_prefix(framing, limits, pre.consumed + input + e));
            },
        }
    }
}

} // verus!
