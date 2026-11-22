//! Proof helpers for the exec response-head parser (`conn/resp_head.rs`): the status line read
//! positionally, splitting a response head at its first CR, one step of the field loop for
//! every reading at once, and the Reject / Incomplete arguments of the streaming parser.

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
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::proofs::contract::*;
#[allow(unused_imports)]
use crate::proofs::m4_head::*;

verus! {

/// The number the three digit octets at 9, 10, 11 denote.
pub open spec fn status_value(line: Seq<u8>) -> nat {
    (100 * (line[9] - 0x30) + 10 * (line[10] - 0x30) + (line[11] - 0x30)) as nat
}

/// A status line, positionally.
pub open spec fn status_line_at(line: Seq<u8>) -> bool {
    &&& line.len() >= 13
    &&& line.subrange(0, 8) == http_version_1_1()
    &&& line[8] == SP
    &&& is_digit(line[9]) && is_digit(line[10]) && is_digit(line[11])
    &&& line[12] == SP
    &&& is_valid_status(status_value(line))
    &&& is_reason_phrase(line.subrange(13, line.len() as int))
}

pub proof fn lemma_status_line_at(line: Seq<u8>, h: ResponseHead)
    requires
        wire_status_line(line, h),
    ensures
        status_line_at(line),
        h.status == status_value(line),
        h.reason == line.subrange(13, line.len() as int),
{
    lemma_status_line_facts(line, h);
    lemma_status_digits(h.status);
    lemma_version_literal();
    let v = http_version_1_1();
    let d = status_digits(h.status);
    let r = h.reason;
    assert forall|k: int| 0 <= k < line.len() implies #[trigger] line[k] == (if k < 8 {
        v[k]
    } else if k == 8 {
        SP
    } else if k < 12 {
        d[k - 9]
    } else if k == 12 {
        SP
    } else {
        r[k - 13]
    }) by {}
    assert(line.subrange(0, 8) =~= v);
    assert(line[8] == SP);
    assert(line[12] == SP);
}

pub proof fn lemma_status_line_build(line: Seq<u8>, fields: Seq<Field>)
    requires
        status_line_at(line),
    ensures
        wire_status_line(
            line,
            ResponseHead { status: status_value(line), reason: line.subrange(13, line.len() as int), fields: fields },
        ),
{
    let s = status_value(line);
    let a = (line[9] - 0x30) as int;
    let b = (line[10] - 0x30) as int;
    let c = (line[11] - 0x30) as int;
    assert(0 <= a <= 9 && 0 <= b <= 9 && 0 <= c <= 9);
    assert(s == 100 * a + 10 * b + c);
    assert(s / 100 == a && (s / 10) % 10 == b && s % 10 == c) by (nonlinear_arith)
        requires
            s == 100 * a + 10 * b + c,
            0 <= a <= 9,
            0 <= b <= 9,
            0 <= c <= 9,
    ;
    let d = status_digits(s);
    assert(d =~= seq![line[9], line[10], line[11]]);
    lemma_version_literal();
    let v = http_version_1_1();
    let r = line.subrange(13, line.len() as int);
    assert(v[0] == line.subrange(0, 8)[0]);
    assert forall|k: int| 0 <= k < 8 implies #[trigger] line[k] == v[k] by {
        assert(line.subrange(0, 8)[k] == line[k]);
    }
    assert(line =~= v + seq![SP] + d + seq![SP] + r);
}

/// Splitting a response head at its first CR.
pub proof fn lemma_resp_split(b: Seq<u8>, g: ResponseHead, q: int)
    requires
        wire_response_head(b, g),
        0 <= q < b.len(),
        b[q] == CR,
        forall|k: int| 0 <= k < q ==> #[trigger] b[k] != CR,
    ensures
        q + 4 <= b.len(),
        b[q + 1] == LF,
        wire_status_line(b.subrange(0, q), g),
        wire_tail(b.subrange(q + 2, b.len() as int), g.fields),
{
    let (rl, fl) = choose|rl: Seq<u8>, fl: Seq<u8>|
        b == rl + crlf() + fl + crlf() && #[trigger] wire_status_line(rl, g) && #[trigger] wire_field_lines(
            fl,
            g.fields,
        );
    lemma_status_line_facts(rl, g);
    lemma_head_index(rl, fl);
    let r = rl.len() as int;
    if q < r {
        assert(line_byte(rl[q]));
        assert(false);
    }
    if r < q {
        assert(b[r] == CR);
        assert(false);
    }
    assert(rl =~= b.subrange(0, q));
    let t = b.subrange(q + 2, b.len() as int);
    assert(t.subrange(0, t.len() - 2) =~= fl);
}

pub proof fn lemma_resp_build(b: Seq<u8>, g: ResponseHead, q: int)
    requires
        0 <= q,
        q + 2 <= b.len(),
        b[q] == CR,
        b[q + 1] == LF,
        wire_status_line(b.subrange(0, q), g),
        wire_tail(b.subrange(q + 2, b.len() as int), g.fields),
    ensures
        wire_response_head(b, g),
{
    let rl = b.subrange(0, q);
    let t = b.subrange(q + 2, b.len() as int);
    let fl = t.subrange(0, t.len() - 2);
    lemma_head_index(rl, fl);
    assert(b =~= rl + crlf() + fl + crlf());
}

/// One step of the exec field loop, for every reading `g` of the response head at once.
pub proof fn lemma_resp_loop_step(h: Seq<u8>, p: int, q: int, k: int)
    requires
        0 <= p <= q < h.len(),
        0 <= k,
        h[q] == CR,
        forall|j: int| p <= j < q ==> #[trigger] h[j] != CR,
    ensures
        forall|g: ResponseHead|
            #[trigger] wire_response_head(h, g) && k <= g.fields.len() && wire_tail(
                h.subrange(p, h.len() as int),
                g.fields.skip(k),
            ) ==> {
                &&& q == p ==> g.fields.len() == k && h.len() - p == 2
                &&& q > p ==> {
                    &&& k < g.fields.len()
                    &&& q + 4 <= h.len()
                    &&& h[q + 1] == LF
                    &&& wire_field_line(h.subrange(p, q), g.fields[k])
                    &&& wire_tail(h.subrange(q + 2, h.len() as int), g.fields.skip(k + 1))
                }
            },
{
    assert forall|g: ResponseHead|
        #[trigger] wire_response_head(h, g) && k <= g.fields.len() && wire_tail(
            h.subrange(p, h.len() as int),
            g.fields.skip(k),
        ) implies {
        &&& q == p ==> g.fields.len() == k && h.len() - p == 2
        &&& q > p ==> {
            &&& k < g.fields.len()
            &&& q + 4 <= h.len()
            &&& h[q + 1] == LF
            &&& wire_field_line(h.subrange(p, q), g.fields[k])
            &&& wire_tail(h.subrange(q + 2, h.len() as int), g.fields.skip(k + 1))
        }
    } by {
        let t = h.subrange(p, h.len() as int);
        let fs = g.fields.skip(k);
        assert(t[q - p] == h[q]);
        assert forall|j: int| 0 <= j < q - p implies #[trigger] t[j] != CR by {
            assert(t[j] == h[p + j]);
        }
        lemma_tail_step(t, fs, q - p);
        if q > p {
            assert(t[q - p + 1] == h[q + 1]);
            assert(fs[0] == g.fields[k]);
            assert(t.subrange(0, q - p) =~= h.subrange(p, q));
            assert(t.subrange(q - p + 2, t.len() as int) =~= h.subrange(q + 2, h.len() as int));
            assert(fs.drop_first() =~= g.fields.skip(k + 1));
        }
    }
}

pub proof fn lemma_resp_ends_at_first_dcrlf(buf: Seq<u8>, ext: Seq<u8>, d: int, n: int, g: ResponseHead)
    requires
        dcrlf_at(buf, d),
        forall|k: int| 0 <= k < d ==> !#[trigger] dcrlf_at(buf, k),
        0 <= n <= (buf + ext).len(),
        wire_response_head((buf + ext).subrange(0, n), g),
    ensures
        n == d + 4,
        (buf + ext).subrange(0, n) == buf.subrange(0, d + 4),
{
    let h = (buf + ext).subrange(0, n);
    lemma_resp_head_shape(h, g);
    if n - 4 < d {
        let i = n - 4;
        assert(h[i] == buf[i] && h[i + 1] == buf[i + 1] && h[i + 2] == buf[i + 2] && h[i + 3] == buf[i + 3]);
        assert(dcrlf_at(buf, i));
        assert(false);
    }
    if n - 4 > d {
        assert(h[d] == buf[d] && h[d + 1] == buf[d + 1] && h[d + 2] == buf[d + 2] && h[d + 3] == buf[d + 3]);
        assert(dcrlf_at(h, d));
        assert(false);
    }
    assert(h =~= buf.subrange(0, d + 4));
}

pub proof fn lemma_resp_reject_after_dcrlf(buf: Seq<u8>, limits: Limits, d: int)
    requires
        dcrlf_at(buf, d),
        forall|k: int| 0 <= k < d ==> !#[trigger] dcrlf_at(buf, k),
        forall|g: ResponseHead| !#[trigger] resp_accepts(buf.subrange(0, d + 4), g, limits),
    ensures
        forall|ext: Seq<u8>| !#[trigger] resp_has_accepted_prefix(buf + ext, limits),
{
    assert forall|ext: Seq<u8>| !#[trigger] resp_has_accepted_prefix(buf + ext, limits) by {
        if resp_has_accepted_prefix(buf + ext, limits) {
            let (n, g) = choose|n: int, g: ResponseHead|
                0 <= n <= (buf + ext).len() && #[trigger] resp_accepts((buf + ext).subrange(0, n), g, limits);
            lemma_resp_ends_at_first_dcrlf(buf, ext, d, n, g);
            assert(resp_accepts(buf.subrange(0, d + 4), g, limits));
        }
    }
}

pub proof fn lemma_resp_no_dcrlf_no_accept(buf: Seq<u8>, ext: Seq<u8>, limits: Limits, lim: int)
    requires
        lim <= buf.len(),
        forall|k: int| 0 <= k && k + 4 <= lim ==> !#[trigger] dcrlf_at(buf, k),
        lim == limits.max_head_len || (ext.len() == 0 && lim == buf.len()),
    ensures
        !resp_has_accepted_prefix(buf + ext, limits),
{
    if resp_has_accepted_prefix(buf + ext, limits) {
        let (n, g) = choose|n: int, g: ResponseHead|
            0 <= n <= (buf + ext).len() && #[trigger] resp_accepts((buf + ext).subrange(0, n), g, limits);
        let h = (buf + ext).subrange(0, n);
        lemma_resp_head_shape(h, g);
        let i = n - 4;
        assert(h[i] == buf[i] && h[i + 1] == buf[i + 1] && h[i + 2] == buf[i + 2] && h[i + 3] == buf[i + 3]);
        assert(dcrlf_at(buf, i));
    }
}

} // verus!
