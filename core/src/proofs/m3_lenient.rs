//! M3: the lenient recipient on field lines of the strict grammar: its framing decision, and
//! the lenient reading of any strictly valid request (`thm_lenient_superset`).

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
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::recipient::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::framing::*;
#[allow(unused_imports)]
use crate::proofs::numbers::*;
#[allow(unused_imports)]
use crate::proofs::m3_transform::*;

verus! {

// ------------------------------------------------------------------ OWS and lists

pub proof fn lemma_trim(o1: Seq<u8>, v: Seq<u8>, o2: Seq<u8>)
    requires
        is_ows(o1),
        is_ows(o2),
        v.len() >= 1 ==> !is_ows_byte(v[0]) && !is_ows_byte(v.last()),
    ensures
        trim_ows(o1 + v + o2) == v,
    decreases o1.len() + o2.len(),
{
    let s = o1 + v + o2;
    if o1.len() > 0 {
        assert(s[0] == o1[0]);
        assert(s.drop_first() =~= o1.drop_first() + v + o2);
        lemma_trim(o1.drop_first(), v, o2);
    } else if o2.len() > 0 {
        if v.len() == 0 {
            assert(s =~= o2);
            assert(s[0] == o2[0]);
            assert(s.drop_first() =~= o1 + v + o2.drop_first());
            lemma_trim(o1, v, o2.drop_first());
        } else {
            assert(s[0] == v[0]);
            assert(s.last() == o2.last());
            assert(s.drop_last() =~= o1 + v + o2.drop_last());
            lemma_trim(o1, v, o2.drop_last());
        }
    } else {
        assert(s =~= v);
        if v.len() >= 1 {
            assert(s[0] == v[0]);
            assert(s.last() == v.last());
        }
    }
}

pub proof fn lemma_comma_pos_none(s: Seq<u8>)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != 0x2C,
    ensures
        comma_pos(s) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s[0] != 0x2C);
        assert forall|i: int| 0 <= i < s.drop_first().len() implies #[trigger] s.drop_first()[i] != 0x2C by {
            assert(s.drop_first()[i] == s[i + 1]);
        }
        lemma_comma_pos_none(s.drop_first());
    }
}

/// A run of digits is a one-element list: itself.
pub proof fn lemma_list_digits(v: Seq<u8>)
    requires
        v.len() >= 1,
        forall|i: int| 0 <= i < v.len() ==> is_digit(#[trigger] v[i]),
    ensures
        list_elements(v) == seq![v],
{
    assert forall|i: int| 0 <= i < v.len() implies #[trigger] v[i] != 0x2C by {
        assert(is_digit(v[i]));
    }
    lemma_comma_pos_none(v);
    assert(list_items(v) == seq![v]);
    assert(is_digit(v[0]));
    assert(is_digit(v.last()));
    lemma_trim(Seq::empty(), v, Seq::empty());
    assert(Seq::<u8>::empty() + v + Seq::<u8>::empty() =~= v);
    assert(list_elements(v) =~= seq![v]);
}

// ------------------------------------------------------------------ one field line

/// A field line of the strict grammar, as the lenient recipient reads it.
pub proof fn lemma_line_named(c: Seq<u8>, f: Field, name: Seq<u8>)
    requires
        wire_field_line(c, f),
        is_token(name),
        !is_framing_lookalike(f),
        name == name_transfer_encoding() || name == name_content_length(),
    ensures
        plain_field_line(c),
        line_named(c, name) <==> eq_ignore_case(f.name, name),
        line_named(c, name) ==> line_value(c, name) == f.value,
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] != CR && c[i] != LF,
        c.len() >= 1,
        c.last() != CR,
{
    lemma_field_line_facts(c, f);
    let (ows1, ows2) = choose|ows1: Seq<u8>, ows2: Seq<u8>|
        #[trigger] is_ows(ows1) && #[trigger] is_ows(ows2) && c == f.name + seq![COLON] + ows1 + f.value + ows2;
    let a = f.name.len() as int;
    let b = name.len() as int;
    assert(c.subrange(0, a) =~= f.name);
    assert(is_token(c.subrange(0, a)));
    assert(plain_field_line(c));
    if a == b {
        assert(c.subrange(0, b) =~= f.name);
        if eq_ignore_case(f.name, name) {
            lemma_eq_ic_folded(f.name, name);
        }
        if line_named(c, name) {
            assert(eq_folded(f.name, name));
            // not a look-alike
            lemma_name_lengths();
            assert(eq_ignore_case(f.name, name));
            let rest = c.subrange(b + 1, c.len() as int);
            assert(rest =~= ows1 + f.value + ows2);
            if f.value.len() >= 1 {
                assert(is_field_vchar(f.value[0]));
                assert(is_field_vchar(f.value[f.value.len() - 1]));
            }
            lemma_trim(ows1, f.value, ows2);
        }
    } else if a > b {
        assert(c[b] == f.name[b]);
        assert(is_tchar(f.name[b]));
        assert(!line_named(c, name));
    } else {
        if line_named(c, name) {
            assert(c[a] == COLON);
            assert(c.subrange(0, b)[a] == c[a]);
            assert(fold_name_octet(c.subrange(0, b)[a]) == fold_name_octet(name[a]));
            assert(is_tchar(name[a]));
            assert(false);
        }
    }
    assert(c.last() == c[c.len() - 1]);
}

/// The lenient framing decision on the field lines of a strict head is the strict one.
pub proof fn lemma_lenient_framing_iff(cs: Seq<Seq<u8>>, head: RequestHead, bl: BodyLimits, f: Framing)
    requires
        cs.len() == head.fields.len(),
        forall|i: int| 0 <= i < cs.len() ==> #[trigger] wire_field_line(cs[i], head.fields[i]),
        !(request_framing(head, bl) is Invalid),
    ensures
        lenient_framing(cs, f) <==> f == request_framing(head, bl),
{
    let fs = head.fields;
    let te = name_transfer_encoding();
    let cl = name_content_length();
    lemma_name_lengths();
    assert(is_token(te));
    assert(is_token(cl));
    assert(!has_framing_lookalike(fs));
    assert forall|i: int| 0 <= i < cs.len() implies {
        &&& plain_field_line(#[trigger] cs[i])
        &&& (line_named(cs[i], te) <==> named(fs[i], te))
        &&& (line_named(cs[i], te) ==> line_value(cs[i], te) == fs[i].value)
        &&& (line_named(cs[i], cl) <==> named(fs[i], cl))
        &&& (line_named(cs[i], cl) ==> line_value(cs[i], cl) == fs[i].value)
    } by {
        assert(wire_field_line(cs[i], fs[i]));
        assert(!is_framing_lookalike(fs[i]));
        lemma_line_named(cs[i], fs[i], te);
        lemma_line_named(cs[i], fs[i], cl);
    }
    assert(!exists|i: int| 0 <= i < cs.len() && !#[trigger] plain_field_line(cs[i]));
    let te_ex = exists|i: int| 0 <= i < cs.len() && #[trigger] line_named(cs[i], te);
    let cl_ex = exists|i: int| 0 <= i < cs.len() && #[trigger] line_named(cs[i], cl);
    lemma_fv_none(fs, te);
    lemma_fv_none(fs, cl);
    if te_ex {
        let i = choose|i: int| 0 <= i < cs.len() && #[trigger] line_named(cs[i], te);
        assert(named(fs[i], te));
    }
    if cl_ex {
        let i = choose|i: int| 0 <= i < cs.len() && #[trigger] line_named(cs[i], cl);
        assert(named(fs[i], cl));
    }
    let fr = request_framing(head, bl);
    let tev = field_values(fs, te);
    let clv = field_values(fs, cl);
    match fr {
        Framing::NoBody => {
            assert(tev.len() == 0 && clv.len() == 0);
            assert(!te_ex) by {
                if te_ex {
                    let i = choose|i: int| 0 <= i < cs.len() && #[trigger] line_named(cs[i], te);
                    assert(!named(fs[i], te));
                }
            }
            assert(!cl_ex) by {
                if cl_ex {
                    let i = choose|i: int| 0 <= i < cs.len() && #[trigger] line_named(cs[i], cl);
                    assert(!named(fs[i], cl));
                }
            }
        },
        Framing::Chunked => {
            assert(tev.len() == 1 && clv.len() == 0);
            let i = lemma_fv_one(fs, te);
            assert(line_named(cs[i], te));
            assert(te_ex);
            assert(!cl_ex) by {
                if cl_ex {
                    let j = choose|j: int| 0 <= j < cs.len() && #[trigger] line_named(cs[j], cl);
                    assert(!named(fs[j], cl));
                }
            }
            assert(line_value(cs[i], te) == fs[i].value);
            assert(eq_ignore_case(fs[i].value, coding_chunked()));
            assert forall|j: int| 0 <= j < cs.len() && j != i implies !line_named(#[trigger] cs[j], te) by {
                assert(!named(fs[j], te));
            }
            assert(te_just_chunked(cs));
        },
        Framing::ContentLength(n) => {
            assert(tev.len() == 0 && clv.len() == 1);
            let i = lemma_fv_one(fs, cl);
            assert(line_named(cs[i], cl));
            assert(cl_ex);
            assert(!te_ex) by {
                if te_ex {
                    let j = choose|j: int| 0 <= j < cs.len() && #[trigger] line_named(cs[j], te);
                    assert(!named(fs[j], te));
                }
            }
            let v = fs[i].value;
            assert(clv[0] == v);
            assert(is_content_length_value(v));
            assert(decimal_value(v) == n);
            lemma_list_digits(v);
            assert(line_value(cs[i], cl) == v);
            assert(list_elements(line_value(cs[i], cl)) == seq![v]);
            assert(cl_all_equal(cs, n)) by {
                assert forall|i2: int, j: int|
                    0 <= i2 < cs.len() && line_named(cs[i2], cl) && 0 <= j < list_elements(line_value(cs[i2], cl)).len()
                        implies digits_of(#[trigger] list_elements(line_value(cs[i2], cl))[j], n) by {
                    assert(named(fs[i2], cl));
                    if i2 != i {
                        assert(!named(fs[i2], cl));
                    }
                    assert(seq![v][j] == v);
                }
            }
            assert forall|m: nat| #[trigger] cl_all_equal(cs, m) implies fr == Framing::ContentLength(m) by {
                assert(seq![v][0] == v);
                assert(digits_of(list_elements(line_value(cs[i], cl))[0], m));
            }
            if f == fr {
                assert forall|m: nat| #[trigger] cl_all_equal(cs, m) implies f == Framing::ContentLength(m) by {
                    assert(seq![v][0] == v);
                    assert(digits_of(list_elements(line_value(cs[i], cl))[0], m));
                }
            }
        },
        Framing::Invalid => {},
    }
}

// ------------------------------------------------------------------ strict is lenient

/// Strict field lines are lenient lines with the same contents.
pub proof fn lemma_fl_lenient(fl: Seq<u8>, fs: Seq<Field>) -> (cs: Seq<Seq<u8>>)
    requires
        wire_field_lines(fl, fs),
    ensures
        lenient_lines(fl, cs),
        cs.len() == fs.len(),
        forall|i: int| 0 <= i < cs.len() ==> #[trigger] wire_field_line(cs[i], fs[i]),
        forall|i: int| 0 <= i < cs.len() ==> (#[trigger] cs[i]).len() >= 1,
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::<Seq<u8>>::empty()
    } else {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fs[0]) && wire_field_lines(
                rest,
                fs.drop_first(),
            );
        let cs0 = lemma_fl_lenient(rest, fs.drop_first());
        lemma_field_line_facts(line, fs[0]);
        assert(line.last() == line[line.len() - 1]);
        assert(line_byte(line[line.len() - 1]));
        assert(lenient_line(line + crlf(), line));
        let cs = seq![line] + cs0;
        assert(cs[0] == line);
        assert(cs.drop_first() =~= cs0);
        assert(fl == (line + crlf()) + rest);
        assert(lenient_lines(fl, cs));
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] wire_field_line(cs[i], fs[i]) && cs[i].len() >= 1 by {
            if i > 0 {
                assert(cs[i] == cs0[i - 1]);
                assert(fs[i] == fs.drop_first()[i - 1]);
                assert(wire_field_line(cs0[i - 1], fs.drop_first()[i - 1]));
            }
        }
        cs
    }
}

/// Strict chunks are lenient chunks.
pub proof fn lemma_chunks_lenient(cb: Seq<u8>, chunks: Seq<Seq<u8>>)
    requires
        wire_chunks(cb, chunks),
    ensures
        lenient_chunks(cb, chunks),
    decreases chunks.len(),
{
    if chunks.len() > 0 {
        let (size, rest) = choose|size: Seq<u8>, rest: Seq<u8>|
            cb == #[trigger] (size + crlf() + chunks[0] + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                == chunks[0].len() && wire_chunks(rest, chunks.drop_first());
        lemma_chunks_lenient(rest, chunks.drop_first());
        lemma_hex_pos(size);
        assert forall|i: int| 0 <= i < size.len() implies #[trigger] size[i] != LF by {
            assert(is_hexdig(size[i]));
        }
        assert(is_hexdig(size[size.len() - 1]));
        assert(lenient_line(size + crlf(), size));
        assert(size.subrange(0, size.len() as int) =~= size);
        assert(lenient_size(size, chunks[0].len()));
        assert(lenient_line(crlf(), Seq::empty())) by {
            assert(Seq::<u8>::empty() + crlf() =~= crlf());
        }
        assert(cb == (size + crlf()) + chunks[0] + crlf() + rest);
    }
}

pub proof fn lemma_crlf_line()
    ensures
        lenient_line(crlf(), Seq::empty()),
        lenient_lines(Seq::empty(), Seq::empty()),
{
    assert(Seq::<u8>::empty() + crlf() =~= crlf());
}

pub proof fn lemma_chunked_lenient(bb: Seq<u8>, d: Seq<u8>, t: Seq<Field>, bl: BodyLimits)
    requires
        wire_chunked_body(bb, d, t, bl),
    ensures
        lenient_chunked(bb, d),
{
    let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        bb == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
            tb,
            t,
        ) && d == concat(chunks) && d.len() <= bl.max_content_length && tb.len() + 2 <= bl.max_trailer_len
            && t.len() <= bl.max_trailer_fields;
    lemma_chunks_lenient(cb, chunks);
    let tls = lemma_fl_lenient(tb, t);
    lemma_crlf_line();
    let lc = seq![0x30u8];
    assert(last_chunk() =~= lc + crlf());
    assert(lenient_line(last_chunk(), lc));
    assert(lc.subrange(0, 1) =~= lc);
    assert(lc.drop_last() =~= Seq::<u8>::empty());
    assert(hex_value(lc) == 16 * hex_value(lc.drop_last()) + hexdig_value(lc.last()));
    assert(hex_value(lc) == 0);
    assert(all_hexdig(lc.subrange(0, 1)));
    assert(hex_value(lc.subrange(0, 1)) == 0);
    assert(lenient_size(lc, 0));
    assert(lenient_chunked(bb, d));
}

pub proof fn lemma_lenient_superset(b: Seq<u8>, r: Request, hl: Limits, bl: BodyLimits)
    requires
        wire_request(b, r, hl, bl),
    ensures
        lenient_request(b, r.body),
{
    let (hb, bb) = choose|hb: Seq<u8>, bb: Seq<u8>|
        b == hb + bb && #[trigger] accepts(hb, r.head, hl) && #[trigger] wire_body(
            request_framing(r.head, bl),
            bl,
            bb,
            r.body,
            r.trailers,
        );
    let (rl, fl) = choose|rl: Seq<u8>, fl: Seq<u8>|
        hb == rl + crlf() + fl + crlf() && #[trigger] wire_request_line(rl, r.head) && #[trigger] wire_field_lines(
            fl,
            r.head.fields,
        );
    lemma_request_line_facts(rl, r.head);
    let cs = lemma_fl_lenient(fl, r.head.fields);
    lemma_crlf_line();
    // the head
    assert(rl.last() == rl[rl.len() - 1]);
    assert(line_byte(rl[rl.len() - 1]));
    assert(lenient_line(rl + crlf(), rl));
    let lines = seq![rl] + cs;
    assert(lines[0] == rl);
    assert(lines.drop_first() =~= cs);
    let mid = rl + crlf() + fl;
    assert(mid == (rl + crlf()) + fl);
    assert(lenient_lines(mid, lines));
    assert forall|i: int| 0 <= i < lines.len() implies (#[trigger] lines[i]).len() >= 1 by {
        if i > 0 {
            assert(lines[i] == cs[i - 1]);
        }
    }
    let pre = Seq::<u8>::empty();
    let empties = Seq::<Seq<u8>>::empty();
    assert(hb == pre + mid + crlf());
    assert(lenient_head(hb, lines));
    // the framing
    let f = request_framing(r.head, bl);
    lemma_lenient_framing_iff(cs, r.head, bl, f);
    assert(lenient_framing(lines.drop_first(), f));
    // the body
    if f is Chunked {
        lemma_chunked_lenient(bb, r.body, r.trailers, bl);
    }
    assert(lenient_body(f, bb, r.body));
}

} // verus!
