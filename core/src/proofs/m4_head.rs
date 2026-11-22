//! M4: the response head. Status-line facts, the CR/LF shape of a whole response head,
//! uniqueness, prefix-freeness, validity and the canonical serializer.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::spec::limits::*;
#[allow(unused_imports)]
use crate::proofs::m3_limits::*;

verus! {

/// The three digits of a status 100..599 are digits and determine it.
pub proof fn lemma_status_digits(s: nat)
    requires
        is_valid_status(s),
    ensures
        status_digits(s).len() == 3,
        is_digit(status_digits(s)[0]) && is_digit(status_digits(s)[1]) && is_digit(status_digits(s)[2]),
        s == 100 * (status_digits(s)[0] - 0x30) + 10 * (status_digits(s)[1] - 0x30) + (status_digits(s)[2] - 0x30),
{
    let d = status_digits(s);
    assert(s / 100 <= 5);
    assert((s / 10) % 10 < 10);
    assert(s % 10 < 10);
    assert(d[0] == 0x30 + s / 100);
    assert(d[1] == 0x30 + (s / 10) % 10);
    assert(d[2] == 0x30 + s % 10);
    assert(s == 10 * (s / 10) + s % 10);
    assert(s / 10 == 10 * ((s / 10) / 10) + (s / 10) % 10);
    assert((s / 10) / 10 == s / 100);
}

/// A status-line, read positionally.
pub proof fn lemma_status_line_facts(line: Seq<u8>, h: ResponseHead)
    requires
        wire_status_line(line, h),
    ensures
        line.len() == 13 + h.reason.len(),
        line_like(line),
        h.reason == line.subrange(13, line.len() as int),
        line[9] == status_digits(h.status)[0],
        line[10] == status_digits(h.status)[1],
        line[11] == status_digits(h.status)[2],
{
    lemma_version_literal();
    lemma_status_digits(h.status);
    let v = http_version_1_1();
    let d = status_digits(h.status);
    let r = h.reason;
    assert(line.len() == 13 + r.len());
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
    assert(r =~= line.subrange(13, line.len() as int));
    assert(line[0] == 0x48);
    assert forall|k: int| 0 <= k < line.len() implies line_byte(#[trigger] line[k]) by {
        if k < 8 {
            assert(line[k] == v[k]);
        } else if k == 8 {
        } else if k < 12 {
            assert(line[k] == d[k - 9]);
        } else if k == 12 {
        } else {
            assert(line[k] == r[k - 13]);
            assert(is_ows_byte(r[k - 13]) || is_field_vchar(r[k - 13]));
        }
    }
}

/// A line has at most one reading as a status-line.
pub proof fn lemma_status_line_unique(line: Seq<u8>, h1: ResponseHead, h2: ResponseHead)
    requires
        wire_status_line(line, h1),
        wire_status_line(line, h2),
    ensures
        h1.status == h2.status,
        h1.reason == h2.reason,
{
    lemma_status_line_facts(line, h1);
    lemma_status_line_facts(line, h2);
    lemma_status_digits(h1.status);
    lemma_status_digits(h2.status);
}

/// Shape of `rl CRLF fl CRLF` for any line-like first line and field lines.
pub proof fn lemma_gen_head_shape(rl: Seq<u8>, fl: Seq<u8>, fields: Seq<Field>)
    requires
        line_like(rl),
        wire_field_lines(fl, fields),
    ensures
        ({
            let b = rl + crlf() + fl + crlf();
            &&& crlf_shape(b)
            &&& dcrlf_at(b, b.len() - 4)
            &&& forall|i: int| 0 <= i < b.len() - 4 ==> !dcrlf_at(b, i)
        }),
{
    let b = rl + crlf() + fl + crlf();
    lemma_field_lines_shape(fl, fields);
    lemma_head_index(rl, fl);
    let r = rl.len() as int;
    let f = fl.len() as int;
    assert forall|p: int| 0 <= p < b.len() implies line_byte(#[trigger] b[p]) || b[p] == CR || b[p] == LF by {
        if p < r {
            assert(line_byte(rl[p]));
        } else if r + 2 <= p < r + 2 + f {
            let j = p - r - 2;
            assert(line_byte(fl[j]) || fl[j] == CR || fl[j] == LF);
        }
    }
    assert forall|p: int| 0 <= p < b.len() && #[trigger] b[p] == CR implies p + 1 < b.len() && b[p + 1] == LF by {
        if p < r {
            assert(line_byte(rl[p]));
        } else if r + 2 <= p < r + 2 + f {
            let j = p - r - 2;
            assert(fl[j] == CR);
            assert(b[p + 1] == fl[j + 1]);
        }
    }
    assert forall|p: int| 0 <= p < b.len() && #[trigger] b[p] == LF implies p >= 1 && b[p - 1] == CR by {
        if p < r {
            assert(line_byte(rl[p]));
        } else if r + 2 <= p < r + 2 + f {
            let j = p - r - 2;
            assert(fl[j] == LF);
            assert(b[p - 1] == fl[j - 1]);
        }
    }
    if f > 0 {
        assert(b[b.len() - 4] == fl[f - 2]);
        assert(b[b.len() - 3] == fl[f - 1]);
        lemma_field_lines_end(fl, fields);
    }
    assert(dcrlf_at(b, b.len() - 4));
    assert forall|i: int| 0 <= i < b.len() - 4 implies !dcrlf_at(b, i) by {
        if dcrlf_at(b, i) {
            if i < r {
                assert(line_byte(rl[i]));
            } else if i == r {
                assert(b[i + 2] == fl[0]);
                assert(is_tchar(fl[0]));
            } else if i == r + 1 {
            } else {
                let j = i - r - 2;
                assert(fl[j] == CR);
                assert(j + 2 < f);
                assert(b[i + 2] == fl[j + 2]);
            }
        }
    }
}

/// Everything about the byte-level shape of a response head.
pub proof fn lemma_resp_head_shape(b: Seq<u8>, h: ResponseHead)
    requires
        wire_response_head(b, h),
    ensures
        b.len() >= 17,
        crlf_shape(b),
        dcrlf_at(b, b.len() - 4),
        forall|i: int| 0 <= i < b.len() - 4 ==> !dcrlf_at(b, i),
{
    let (sl, fl) = choose|sl: Seq<u8>, fl: Seq<u8>|
        b == sl + crlf() + fl + crlf() && #[trigger] wire_status_line(sl, h) && #[trigger] wire_field_lines(
            fl,
            h.fields,
        );
    lemma_status_line_facts(sl, h);
    lemma_gen_head_shape(sl, fl, h.fields);
}

/// A response head has at most one reading.
pub proof fn lemma_resp_head_unique(b: Seq<u8>, h1: ResponseHead, h2: ResponseHead)
    requires
        wire_response_head(b, h1),
        wire_response_head(b, h2),
    ensures
        h1 == h2,
{
    let (s1, f1) = choose|sl: Seq<u8>, fl: Seq<u8>|
        b == sl + crlf() + fl + crlf() && #[trigger] wire_status_line(sl, h1) && #[trigger] wire_field_lines(
            fl,
            h1.fields,
        );
    let (s2, f2) = choose|sl: Seq<u8>, fl: Seq<u8>|
        b == sl + crlf() + fl + crlf() && #[trigger] wire_status_line(sl, h2) && #[trigger] wire_field_lines(
            fl,
            h2.fields,
        );
    lemma_status_line_facts(s1, h1);
    lemma_status_line_facts(s2, h2);
    lemma_head_index(s1, f1);
    lemma_head_index(s2, f2);
    let n1 = s1.len() as int;
    let n2 = s2.len() as int;
    if n1 < n2 {
        assert(b[n1] == CR);
        assert(line_byte(s2[n1]));
        assert(false);
    }
    if n2 < n1 {
        assert(b[n2] == CR);
        assert(line_byte(s1[n2]));
        assert(false);
    }
    assert(s1 =~= s2) by {
        assert forall|k: int| 0 <= k < n1 implies s1[k] == s2[k] by {
            assert(b[k] == s1[k]);
            assert(b[k] == s2[k]);
        }
    }
    assert(f1 =~= f2) by {
        assert forall|k: int| 0 <= k < f1.len() implies f1[k] == f2[k] by {
            assert(b[k + n1 + 2] == f1[k]);
            assert(b[k + n1 + 2] == f2[k]);
        }
    }
    lemma_status_line_unique(s1, h1, h2);
    lemma_field_lines_unique(f1, h1.fields, h2.fields);
}

/// No response head is a proper prefix of another.
pub proof fn lemma_resp_prefix_free(b1: Seq<u8>, h1: ResponseHead, b2: Seq<u8>, h2: ResponseHead)
    requires
        wire_response_head(b1, h1),
        wire_response_head(b2, h2),
        b1.is_prefix_of(b2),
    ensures
        b1 == b2,
{
    lemma_resp_head_shape(b1, h1);
    lemma_resp_head_shape(b2, h2);
    let i = b1.len() - 4;
    assert(b1[i] == b2[i] && b1[i + 1] == b2[i + 1] && b1[i + 2] == b2[i + 2] && b1[i + 3] == b2[i + 3]);
    assert(dcrlf_at(b2, i));
    assert(b1.len() == b2.len());
    assert(b1 =~= b2);
}

/// Every parsed response head is well-formed.
pub proof fn lemma_resp_head_valid(b: Seq<u8>, h: ResponseHead)
    requires
        wire_response_head(b, h),
    ensures
        valid_response_head(h),
{
    let (sl, fl) = choose|sl: Seq<u8>, fl: Seq<u8>|
        b == sl + crlf() + fl + crlf() && #[trigger] wire_status_line(sl, h) && #[trigger] wire_field_lines(
            fl,
            h.fields,
        );
    lemma_field_lines_valid(fl, h.fields);
}

/// The canonical spelling of a well-formed response head is a wire spelling of it.
pub proof fn lemma_resp_serialize_wire(h: ResponseHead)
    requires
        valid_response_head(h),
    ensures
        wire_response_head(serialize_response_head(h), h),
{
    lemma_serialize_fields_wire(h.fields);
    let sl = http_version_1_1() + seq![SP] + status_digits(h.status) + seq![SP] + h.reason;
    assert(wire_status_line(sl, h));
    assert(serialize_response_head(h) =~= sl + crlf() + serialize_fields(h.fields) + crlf());
}

/// The canonical spelling of a well-formed head whose lines fit is accepted.
pub proof fn lemma_resp_ser_accepts(h: ResponseHead, l: Limits)
    requires
        valid_response_head(h),
        serialize_response_head(h).len() <= l.max_head_len,
        h.fields.len() <= l.max_fields,
        13 + h.reason.len() <= l.max_line_len,
        forall|i: int| 0 <= i < h.fields.len() ==> (#[trigger] h.fields[i]).name.len() + 2 + h.fields[i].value.len()
            <= l.max_line_len,
    ensures
        resp_accepts(serialize_response_head(h), h, l),
{
    lemma_resp_serialize_wire(h);
    let max = l.max_line_len as int;
    let sl = http_version_1_1() + seq![SP] + status_digits(h.status) + seq![SP] + h.reason;
    lemma_sf_lines(h.fields, max);
    lemma_sw_short(sl, max);
    lemma_sw_join(sl, serialize_fields(h.fields) + crlf(), max);
    assert(serialize_response_head(h) =~= sl + crlf() + (serialize_fields(h.fields) + crlf()));
    assert(fields_only(h.fields).fields == h.fields);
}

} // verus!
