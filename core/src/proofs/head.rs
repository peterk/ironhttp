//! Line structure of a whole request head.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use super::lines::*;

verus! {

/// CR LF CR LF starts at index `i` of `s`.
pub open spec fn dcrlf_at(s: Seq<u8>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 4 <= s.len()
    &&& s[i] == CR
    &&& s[i + 1] == LF
    &&& s[i + 2] == CR
    &&& s[i + 3] == LF
}

/// CR/LF discipline of a byte string made of "line CRLF" pieces (and of a whole head):
/// only line octets, CR and LF; every CR is followed by LF; every LF is preceded by CR.
pub open spec fn crlf_shape(s: Seq<u8>) -> bool {
    &&& forall|p: int| 0 <= p < s.len() ==> line_byte(#[trigger] s[p]) || s[p] == CR || s[p] == LF
    &&& forall|p: int| 0 <= p < s.len() && #[trigger] s[p] == CR ==> p + 1 < s.len() && s[p + 1] == LF
    &&& forall|p: int| 0 <= p < s.len() && #[trigger] s[p] == LF ==> p >= 1 && s[p - 1] == CR
}

/// Shape of  *( field-line CRLF ):  `crlf_shape`, and every line is non-empty, i.e. the
/// octet after a CRLF (and the first octet) is never CR.
pub open spec fn field_lines_shape(s: Seq<u8>) -> bool {
    &&& crlf_shape(s)
    &&& s.len() > 0 ==> s.len() >= 4 && is_tchar(s[0])
    &&& forall|p: int| 0 <= p < s.len() && #[trigger] s[p] == CR && p + 2 < s.len() ==> s[p + 2] != CR
}

/// Octets of `line + CRLF + rest`, by position.
pub proof fn lemma_line_crlf_rest_index(line: Seq<u8>, rest: Seq<u8>)
    ensures
        (line + crlf() + rest).len() == line.len() + 2 + rest.len(),
        forall|p: int|
            0 <= p < line.len() + 2 + rest.len() ==> #[trigger] (line + crlf() + rest)[p] == (if p < line.len() {
                line[p]
            } else if p == line.len() {
                CR
            } else if p == line.len() + 1 {
                LF
            } else {
                rest[p - line.len() - 2]
            }),
{
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
}

pub proof fn lemma_field_lines_shape(fl: Seq<u8>, fields: Seq<Field>)
    requires
        wire_field_lines(fl, fields),
    ensures
        field_lines_shape(fl),
        fields.len() == 0 <==> fl.len() == 0,
    decreases fields.len(),
{
    if fields.len() == 0 {
    } else {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fields[0]) && wire_field_lines(
                rest,
                fields.drop_first(),
            );
        lemma_field_line_facts(line, fields[0]);
        lemma_field_lines_shape(rest, fields.drop_first());
        lemma_line_crlf_rest_index(line, rest);
        let n = line.len() as int;
        assert(fl[0] == line[0]);
        assert forall|p: int| 0 <= p < fl.len() implies line_byte(#[trigger] fl[p]) || fl[p] == CR || fl[p]
            == LF by {
            if p < n {
                assert(line_byte(line[p]));
            } else if p >= n + 2 {
                assert(line_byte(rest[p - n - 2]) || rest[p - n - 2] == CR || rest[p - n - 2] == LF);
            }
        }
        assert forall|p: int| 0 <= p < fl.len() && #[trigger] fl[p] == CR implies p + 1 < fl.len() && fl[p + 1]
            == LF && (p + 2 < fl.len() ==> fl[p + 2] != CR) by {
            if p < n {
                assert(line_byte(line[p]));
            } else if p == n {
                if p + 2 < fl.len() {
                    assert(fl[p + 2] == rest[0]);
                    assert(is_tchar(rest[0]));
                }
            } else if p == n + 1 {
            } else {
                let j = p - n - 2;
                assert(rest[j] == CR);
                assert(fl[p + 1] == rest[j + 1]);
                if p + 2 < fl.len() {
                    assert(fl[p + 2] == rest[j + 2]);
                }
            }
        }
        assert forall|p: int| 0 <= p < fl.len() && #[trigger] fl[p] == LF implies p >= 1 && fl[p - 1] == CR by {
            if p < n {
                assert(line_byte(line[p]));
            } else if p >= n + 2 {
                let j = p - n - 2;
                assert(rest[j] == LF);
                assert(j >= 1 && rest[j - 1] == CR);
                assert(fl[p - 1] == rest[j - 1]);
            }
        }
    }
}

/// The tail of a head after the request-line's CRLF:  *( field-line CRLF ) CRLF
pub open spec fn wire_tail(t: Seq<u8>, fields: Seq<Field>) -> bool {
    &&& t.len() >= 2
    &&& t[t.len() - 2] == CR
    &&& t[t.len() - 1] == LF
    &&& wire_field_lines(t.subrange(0, t.len() - 2), fields)
}

/// Octets of a head `rl CRLF fl CRLF`, by position.
pub proof fn lemma_head_index(rl: Seq<u8>, fl: Seq<u8>)
    ensures
        (rl + crlf() + fl + crlf()).len() == rl.len() + fl.len() + 4,
        forall|p: int|
            0 <= p < rl.len() + fl.len() + 4 ==> #[trigger] (rl + crlf() + fl + crlf())[p] == (if p < rl.len() {
                rl[p]
            } else if p == rl.len() {
                CR
            } else if p == rl.len() + 1 {
                LF
            } else if p < rl.len() + 2 + fl.len() {
                fl[p - rl.len() - 2]
            } else if p == rl.len() + 2 + fl.len() {
                CR
            } else {
                LF
            }),
{
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
}

/// Everything about the byte-level shape of a head.
pub proof fn lemma_head_shape(b: Seq<u8>, m: RequestHead)
    requires
        wire_request_head(b, m),
    ensures
        b.len() >= 16,
        crlf_shape(b),
        dcrlf_at(b, b.len() - 4),
        forall|i: int| 0 <= i < b.len() - 4 ==> !dcrlf_at(b, i),
{
    let (rl, fl) = choose|rl: Seq<u8>, fl: Seq<u8>|
        b == rl + crlf() + fl + crlf() && #[trigger] wire_request_line(rl, m) && #[trigger] wire_field_lines(
            fl,
            m.fields,
        );
    lemma_request_line_facts(rl, m);
    lemma_field_lines_shape(fl, m.fields);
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
        assert(fl[f - 1] == LF || fl[f - 1] != LF);
        assert(b[b.len() - 4] == fl[f - 2]);
        assert(b[b.len() - 3] == fl[f - 1]);
        // the field lines end with CR LF: the last octet precedes the final CR ... argue
        // through the shape: the last line's CRLF
        lemma_field_lines_end(fl, m.fields);
    }
    assert(dcrlf_at(b, b.len() - 4));
    assert forall|i: int| 0 <= i < b.len() - 4 implies !dcrlf_at(b, i) by {
        if dcrlf_at(b, i) {
            if i < r {
                assert(line_byte(rl[i]));
            } else if i == r {
                // b[i+2] is the first octet of fl (f > 0 because i < len - 4)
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

/// Non-empty field lines end with CR LF.
pub proof fn lemma_field_lines_end(fl: Seq<u8>, fields: Seq<Field>)
    requires
        wire_field_lines(fl, fields),
        fl.len() > 0,
    ensures
        fl.len() >= 2,
        fl[fl.len() - 2] == CR,
        fl[fl.len() - 1] == LF,
    decreases fields.len(),
{
    let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
        fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fields[0]) && wire_field_lines(
            rest,
            fields.drop_first(),
        );
    lemma_line_crlf_rest_index(line, rest);
    if rest.len() > 0 {
        lemma_field_lines_end(rest, fields.drop_first());
        assert(fl[fl.len() - 2] == rest[rest.len() - 2]);
        assert(fl[fl.len() - 1] == rest[rest.len() - 1]);
    }
}

/// Splitting a head at its first CR: request-line before, tail after the CRLF.
pub proof fn lemma_head_split(b: Seq<u8>, m: RequestHead, q: int)
    requires
        wire_request_head(b, m),
        0 <= q < b.len(),
        b[q] == CR,
        forall|k: int| 0 <= k < q ==> #[trigger] b[k] != CR,
    ensures
        q + 4 <= b.len(),
        b[q + 1] == LF,
        wire_request_line(b.subrange(0, q), m),
        wire_tail(b.subrange(q + 2, b.len() as int), m.fields),
{
    let (rl, fl) = choose|rl: Seq<u8>, fl: Seq<u8>|
        b == rl + crlf() + fl + crlf() && #[trigger] wire_request_line(rl, m) && #[trigger] wire_field_lines(
            fl,
            m.fields,
        );
    lemma_request_line_facts(rl, m);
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

/// The converse of `lemma_head_split`.
pub proof fn lemma_head_build(b: Seq<u8>, m: RequestHead, q: int)
    requires
        0 <= q,
        q + 2 <= b.len(),
        b[q] == CR,
        b[q + 1] == LF,
        wire_request_line(b.subrange(0, q), m),
        wire_tail(b.subrange(q + 2, b.len() as int), m.fields),
    ensures
        wire_request_head(b, m),
{
    let rl = b.subrange(0, q);
    let t = b.subrange(q + 2, b.len() as int);
    let fl = t.subrange(0, t.len() - 2);
    lemma_head_index(rl, fl);
    assert(b =~= rl + crlf() + fl + crlf());
}

/// One step through a tail whose first CR is at `q`: either the tail is the final empty
/// line, or it starts with a field-line for `fields[0]`.
pub proof fn lemma_tail_step(t: Seq<u8>, fields: Seq<Field>, q: int)
    requires
        wire_tail(t, fields),
        0 <= q < t.len(),
        t[q] == CR,
        forall|k: int| 0 <= k < q ==> #[trigger] t[k] != CR,
    ensures
        q == 0 ==> fields.len() == 0 && t.len() == 2,
        q > 0 ==> {
            &&& fields.len() > 0
            &&& q + 4 <= t.len()
            &&& t[q + 1] == LF
            &&& wire_field_line(t.subrange(0, q), fields[0])
            &&& wire_tail(t.subrange(q + 2, t.len() as int), fields.drop_first())
        },
{
    let fl = t.subrange(0, t.len() - 2);
    if fields.len() == 0 {
        assert(fl.len() == 0);
    } else {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fields[0]) && wire_field_lines(
                rest,
                fields.drop_first(),
            );
        lemma_field_line_facts(line, fields[0]);
        lemma_line_crlf_rest_index(line, rest);
        let n = line.len() as int;
        assert(forall|p: int| 0 <= p < fl.len() ==> fl[p] == t[p]);
        if q < n {
            assert(t[q] == fl[q]);
            assert(line_byte(line[q]));
            assert(false);
        }
        if n < q {
            assert(t[n] == fl[n]);
            assert(false);
        }
        assert(t[q + 1] == fl[q + 1]);
        assert(line =~= t.subrange(0, q));
        let t2 = t.subrange(q + 2, t.len() as int);
        assert(t2.subrange(0, t2.len() - 2) =~= rest);
    }
}

/// The final empty line is a tail with no fields.
pub proof fn lemma_tail_nil(t: Seq<u8>)
    requires
        t.len() == 2,
        t[0] == CR,
        t[1] == LF,
    ensures
        wire_tail(t, Seq::<Field>::empty()),
{
    assert(t.subrange(0, 0).len() == 0);
}

/// Appending one more "field-line CRLF".
pub proof fn lemma_field_lines_push(a: Seq<u8>, fs: Seq<Field>, line: Seq<u8>, f: Field)
    requires
        wire_field_lines(a, fs),
        wire_field_line(line, f),
    ensures
        wire_field_lines(a + line + crlf(), fs.push(f)),
    decreases fs.len(),
{
    let fs2 = fs.push(f);
    if fs.len() == 0 {
        let rest = Seq::<u8>::empty();
        assert(fs2[0] == f);
        assert(fs2.drop_first() =~= Seq::<Field>::empty());
        assert(wire_field_lines(rest, fs2.drop_first()));
        assert(a + line + crlf() =~= line + crlf() + rest);
        assert(a + line + crlf() == line + crlf() + rest);
    } else {
        let (l0, r0) = choose|l0: Seq<u8>, r0: Seq<u8>|
            a == #[trigger] (l0 + crlf() + r0) && wire_field_line(l0, fs[0]) && wire_field_lines(
                r0,
                fs.drop_first(),
            );
        lemma_field_lines_push(r0, fs.drop_first(), line, f);
        let rest = r0 + line + crlf();
        assert(fs2[0] == fs[0]);
        assert(fs2.drop_first() =~= fs.drop_first().push(f));
        assert(a + line + crlf() =~= l0 + crlf() + rest);
        assert(a + line + crlf() == l0 + crlf() + rest);
    }
}

/// Field lines spell at most one field sequence.
pub proof fn lemma_field_lines_unique(fl: Seq<u8>, f1: Seq<Field>, f2: Seq<Field>)
    requires
        wire_field_lines(fl, f1),
        wire_field_lines(fl, f2),
    ensures
        f1 == f2,
    decreases f1.len(),
{
    lemma_field_lines_shape(fl, f1);
    lemma_field_lines_shape(fl, f2);
    if f1.len() == 0 {
        assert(f1 =~= f2);
    } else {
        let (l1, r1) = choose|l1: Seq<u8>, r1: Seq<u8>|
            fl == #[trigger] (l1 + crlf() + r1) && wire_field_line(l1, f1[0]) && wire_field_lines(
                r1,
                f1.drop_first(),
            );
        let (l2, r2) = choose|l2: Seq<u8>, r2: Seq<u8>|
            fl == #[trigger] (l2 + crlf() + r2) && wire_field_line(l2, f2[0]) && wire_field_lines(
                r2,
                f2.drop_first(),
            );
        lemma_field_line_facts(l1, f1[0]);
        lemma_field_line_facts(l2, f2[0]);
        lemma_line_crlf_rest_index(l1, r1);
        lemma_line_crlf_rest_index(l2, r2);
        let n1 = l1.len() as int;
        let n2 = l2.len() as int;
        if n1 < n2 {
            assert(fl[n1] == CR);
            assert(line_byte(l2[n1]));
            assert(false);
        }
        if n2 < n1 {
            assert(fl[n2] == CR);
            assert(line_byte(l1[n2]));
            assert(false);
        }
        assert(l1 =~= l2) by {
            assert forall|k: int| 0 <= k < n1 implies l1[k] == l2[k] by {
                assert(fl[k] == l1[k]);
                assert(fl[k] == l2[k]);
            }
        }
        assert(r1 =~= r2) by {
            assert forall|k: int| 0 <= k < r1.len() implies r1[k] == r2[k] by {
                assert(fl[k + n1 + 2] == r1[k]);
                assert(fl[k + n1 + 2] == r2[k]);
            }
        }
        lemma_field_line_unique(l1, f1[0], f2[0]);
        lemma_field_lines_unique(r1, f1.drop_first(), f2.drop_first());
        assert(f1 =~= f2) by {
            assert forall|i: int| 0 <= i < f1.len() implies f1[i] == f2[i] by {
                if i > 0 {
                    assert(f1[i] == f1.drop_first()[i - 1]);
                    assert(f2[i] == f2.drop_first()[i - 1]);
                }
            }
        }
    }
}

/// Field lines only spell valid fields.
pub proof fn lemma_field_lines_valid(fl: Seq<u8>, fields: Seq<Field>)
    requires
        wire_field_lines(fl, fields),
    ensures
        forall|i: int| 0 <= i < fields.len() ==> valid_field(#[trigger] fields[i]),
    decreases fields.len(),
{
    if fields.len() > 0 {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fields[0]) && wire_field_lines(
                rest,
                fields.drop_first(),
            );
        lemma_field_lines_valid(rest, fields.drop_first());
        assert forall|i: int| 0 <= i < fields.len() implies valid_field(#[trigger] fields[i]) by {
            if i > 0 {
                assert(fields[i] == fields.drop_first()[i - 1]);
            }
        }
    }
}

/// A head has at most one reading.
pub proof fn lemma_head_unique(b: Seq<u8>, m1: RequestHead, m2: RequestHead)
    requires
        wire_request_head(b, m1),
        wire_request_head(b, m2),
    ensures
        m1 == m2,
{
    let (rl1, fl1) = choose|rl: Seq<u8>, fl: Seq<u8>|
        b == rl + crlf() + fl + crlf() && #[trigger] wire_request_line(rl, m1) && #[trigger] wire_field_lines(
            fl,
            m1.fields,
        );
    lemma_request_line_facts(rl1, m1);
    lemma_head_index(rl1, fl1);
    let q = rl1.len() as int;
    assert(b[q] == CR);
    assert forall|k: int| 0 <= k < q implies #[trigger] b[k] != CR by {
        assert(line_byte(rl1[k]));
    }
    lemma_head_split(b, m1, q);
    lemma_head_split(b, m2, q);
    lemma_request_line_unique(b.subrange(0, q), m1, m2);
    let t = b.subrange(q + 2, b.len() as int);
    lemma_field_lines_unique(t.subrange(0, t.len() - 2), m1.fields, m2.fields);
}

/// The canonical spelling of valid fields is a wire spelling of them.
pub proof fn lemma_serialize_fields_wire(fields: Seq<Field>)
    requires
        forall|i: int| 0 <= i < fields.len() ==> valid_field(#[trigger] fields[i]),
    ensures
        wire_field_lines(serialize_fields(fields), fields),
    decreases fields.len(),
{
    if fields.len() > 0 {
        let f = fields[0];
        assert(valid_field(f));
        let ows1 = seq![SP];
        let ows2 = Seq::<u8>::empty();
        let line = f.name + seq![COLON] + ows1 + f.value + ows2;
        assert(is_ows(ows1) && is_ows(ows2));
        assert(wire_field_line(line, f));
        let rest = serialize_fields(fields.drop_first());
        assert forall|i: int| 0 <= i < fields.drop_first().len() implies valid_field(
            #[trigger] fields.drop_first()[i],
        ) by {
            assert(fields.drop_first()[i] == fields[i + 1]);
        }
        lemma_serialize_fields_wire(fields.drop_first());
        assert(serialize_field(f) =~= line + crlf());
        assert(serialize_fields(fields) =~= line + crlf() + rest);
        assert(serialize_fields(fields) == line + crlf() + rest);
    }
}

/// The canonical spelling of a valid head is a wire spelling of it.
pub proof fn lemma_serialize_wire(m: RequestHead)
    requires
        valid_request_head(m),
    ensures
        wire_request_head(serialize_request_head(m), m),
{
    lemma_serialize_fields_wire(m.fields);
    let rl = m.method + seq![SP] + m.target + seq![SP] + http_version_1_1();
    let fl = serialize_fields(m.fields);
    assert(wire_request_line(rl, m));
    assert(serialize_request_head(m) =~= rl + crlf() + fl + crlf());
}

/// Serializing one more field appends its canonical line.
pub proof fn lemma_serialize_fields_push(fs: Seq<Field>, f: Field)
    ensures
        serialize_fields(fs.push(f)) == serialize_fields(fs) + serialize_field(f),
    decreases fs.len(),
{
    let fs2 = fs.push(f);
    if fs.len() == 0 {
        assert(fs2[0] == f);
        assert(fs2.drop_first() =~= Seq::<Field>::empty());
        assert(serialize_fields(fs2.drop_first()) =~= Seq::<u8>::empty());
        assert(serialize_fields(fs2) =~= serialize_fields(fs) + serialize_field(f));
    } else {
        lemma_serialize_fields_push(fs.drop_first(), f);
        assert(fs2[0] == fs[0]);
        assert(fs2.drop_first() =~= fs.drop_first().push(f));
        assert(serialize_fields(fs2) =~= serialize_fields(fs) + serialize_field(f));
    }
}

} // verus!
