//! M3: the forwarded head is within the output limits of `out_limits_ok`.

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
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::stream::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::m3_numbers::*;
#[allow(unused_imports)]
use crate::proofs::m3_transform::*;
#[allow(unused_imports)]
use crate::proofs::m3_output::*;

verus! {

/// Clause 3 of `within_limits`: every CR/LF-free stretch is at most `max` octets.
pub open spec fn sw(b: Seq<u8>, max: int) -> bool {
    forall|i: int, j: int| 0 <= i <= j <= b.len() && #[trigger] no_cr_lf(b.subrange(i, j)) ==> j - i <= max
}

pub proof fn lemma_sw_short(s: Seq<u8>, max: int)
    requires
        s.len() <= max,
    ensures
        sw(s, max),
{
}

pub proof fn lemma_sw_sub(s: Seq<u8>, max: int, a: int, c: int)
    requires
        sw(s, max),
        0 <= a <= c <= s.len(),
    ensures
        sw(s.subrange(a, c), max),
{
    let t = s.subrange(a, c);
    assert forall|i: int, j: int| 0 <= i <= j <= t.len() && #[trigger] no_cr_lf(t.subrange(i, j)) implies j - i
        <= max by {
        assert(t.subrange(i, j) =~= s.subrange(a + i, a + j));
        assert(no_cr_lf(s.subrange(a + i, a + j)));
    }
}

pub proof fn lemma_sw_join(a: Seq<u8>, b: Seq<u8>, max: int)
    requires
        sw(a, max),
        sw(b, max),
        max >= 0,
    ensures
        sw(a + crlf() + b, max),
{
    let s = a + crlf() + b;
    let n = a.len() as int;
    assert(s[n] == CR);
    assert(s[n + 1] == LF);
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() && #[trigger] no_cr_lf(s.subrange(i, j)) implies j - i
        <= max by {
        let t = s.subrange(i, j);
        if j <= n {
            assert(t =~= a.subrange(i, j));
        } else if i >= n + 2 {
            assert(t =~= b.subrange(i - n - 2, j - n - 2));
        } else if i <= n {
            assert(t[n - i] == s[n]);
        } else {
            // i == n + 1
            if j > i {
                assert(t[0] == s[n + 1]);
            }
        }
    }
}

pub proof fn lemma_line_like_no_cr_lf(s: Seq<u8>)
    requires
        forall|k: int| 0 <= k < s.len() ==> line_byte(#[trigger] s[k]),
    ensures
        no_cr_lf(s),
{
}

pub proof fn lemma_sf_append(a: Seq<Field>, b: Seq<Field>)
    ensures
        serialize_fields(a + b) == serialize_fields(a) + serialize_fields(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(serialize_fields(a) + serialize_fields(b) =~= serialize_fields(b));
    } else {
        lemma_sf_append(a.drop_first(), b);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        assert((a + b)[0] == a[0]);
        assert(serialize_fields(a + b) =~= serialize_fields(a) + serialize_fields(b));
    }
}

pub proof fn lemma_sf_one(f: Field)
    ensures
        serialize_fields(seq![f]).len() == f.name.len() + f.value.len() + 4,
{
    assert(seq![f][0] == f);
    assert(seq![f].drop_first() =~= Seq::<Field>::empty());
    assert(serialize_fields(seq![f].drop_first()) =~= Seq::<u8>::empty());
    assert(serialize_fields(seq![f]) =~= serialize_field(f));
    assert(serialize_field(f) =~= f.name + seq![COLON, SP] + f.value + crlf());
}

pub proof fn lemma_sf_kept_len(fs: Seq<Field>, all: Seq<Field>)
    ensures
        serialize_fields(kept_fields(fs, all)).len() <= serialize_fields(fs).len(),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_sf_kept_len(fs.drop_first(), all);
        if !dropped_field(fs[0], all) {
            let k = kept_fields(fs, all);
            assert(k[0] == fs[0]);
            assert(k.drop_first() =~= kept_fields(fs.drop_first(), all));
        }
    }
}

/// Canonical field lines that are each at most `max` octets.
pub proof fn lemma_sf_lines(fs: Seq<Field>, max: int)
    requires
        max >= 0,
        forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).name.len() + 2 + fs[i].value.len() <= max,
    ensures
        sw(serialize_fields(fs) + crlf(), max),
    decreases fs.len(),
{
    if fs.len() == 0 {
        lemma_sw_short(Seq::<u8>::empty(), max);
        assert(serialize_fields(fs) + crlf() =~= Seq::<u8>::empty() + crlf() + Seq::<u8>::empty());
        lemma_sw_join(Seq::<u8>::empty(), Seq::<u8>::empty(), max);
    } else {
        let f = fs[0];
        let rest = fs.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).name.len() + 2 + rest[i].value.len()
            <= max by {
            assert(rest[i] == fs[i + 1]);
        }
        lemma_sf_lines(rest, max);
        let line = f.name + seq![COLON, SP] + f.value;
        lemma_sw_short(line, max);
        lemma_sw_join(line, serialize_fields(rest) + crlf(), max);
        assert(serialize_fields(fs) + crlf() =~= line + crlf() + (serialize_fields(rest) + crlf()));
    }
}

/// The received field lines bound the forwarded ones.
pub proof fn lemma_wire_fl_bounds(fl: Seq<u8>, fs: Seq<Field>, max: int)
    requires
        wire_field_lines(fl, fs),
        sw(fl, max),
    ensures
        serialize_fields(fs).len() <= fl.len() + fs.len(),
        forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).name.len() + 1 + fs[i].value.len() <= max,
    decreases fs.len(),
{
    if fs.len() > 0 {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fs[0]) && wire_field_lines(
                rest,
                fs.drop_first(),
            );
        let f = fs[0];
        let (ows1, ows2) = choose|ows1: Seq<u8>, ows2: Seq<u8>|
            #[trigger] is_ows(ows1) && #[trigger] is_ows(ows2) && line == f.name + seq![COLON] + ows1 + f.value + ows2;
        lemma_field_line_facts(line, f);
        let l = line.len() as int;
        assert(fl.subrange(0, l) =~= line);
        lemma_line_like_no_cr_lf(line);
        assert(no_cr_lf(fl.subrange(0, l)));
        assert(l <= max);
        assert(rest =~= fl.subrange(l + 2, fl.len() as int));
        lemma_sw_sub(fl, max, l + 2, fl.len() as int);
        lemma_wire_fl_bounds(rest, fs.drop_first(), max);
        assert forall|i: int| 0 <= i < fs.len() implies (#[trigger] fs[i]).name.len() + 1 + fs[i].value.len()
            <= max by {
            if i > 0 {
                assert(fs[i] == fs.drop_first()[i - 1]);
            }
        }
    }
}

/// What an accepted head says about its own size.
pub proof fn lemma_in_head(hb: Seq<u8>, m: RequestHead, hl: Limits)
    requires
        accepts(hb, m, hl),
    ensures
        hb.len() <= hl.max_head_len,
        m.fields.len() <= hl.max_fields,
        m.method.len() + m.target.len() + 10 <= hl.max_line_len,
        m.method.len() + m.target.len() + 10 + 4 + serialize_fields(m.fields).len() <= hb.len() + m.fields.len(),
        forall|i: int|
            0 <= i < m.fields.len() ==> (#[trigger] m.fields[i]).name.len() + 1 + m.fields[i].value.len()
                <= hl.max_line_len,
{
    let max = hl.max_line_len as int;
    let (rl, fl) = choose|rl: Seq<u8>, fl: Seq<u8>|
        hb == rl + crlf() + fl + crlf() && #[trigger] wire_request_line(rl, m) && #[trigger] wire_field_lines(
            fl,
            m.fields,
        );
    assert(sw(hb, max));
    lemma_request_line_facts(rl, m);
    let r = rl.len() as int;
    assert(hb.subrange(0, r) =~= rl);
    lemma_line_like_no_cr_lf(rl);
    assert(no_cr_lf(hb.subrange(0, r)));
    assert(fl =~= hb.subrange(r + 2, r + 2 + fl.len()));
    lemma_sw_sub(hb, max, r + 2, r + 2 + fl.len());
    lemma_wire_fl_bounds(fl, m.fields, max);
}

/// The forwarded head of an accepted request is accepted under the output limits.
pub proof fn lemma_out_accepts(cfg: ProxyConfigView, x: Seq<u8>, r: Request, o: Request, pieces: Seq<Seq<u8>>, out: Limits)
    requires
        proxy_config_wf(cfg),
        out_limits_ok(cfg, out),
        wire_request(x, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        concat(pieces) == r.body,
    ensures
        accepts(serialize_request_head(o.head), o.head, out),
{
    let inl = cfg.head_limits;
    let bl = cfg.body_limits;
    let p = cfg.pseudonym.len() as int;
    let max = out.max_line_len as int;
    lemma_forwarded(cfg, x, r, o, pieces);
    let (hb, bb) = choose|hb: Seq<u8>, bb: Seq<u8>|
        x == hb + bb && #[trigger] accepts(hb, r.head, inl) && #[trigger] wire_body(
            request_framing(r.head, bl),
            bl,
            bb,
            r.body,
            r.trailers,
        );
    lemma_in_head(hb, r.head, inl);
    lemma_origin_target(r.head.target);
    lemma_name_lengths();
    let all = r.head.fields;
    let k = kept_fields(all, all);
    let fr = request_framing(r.head, bl);
    let frs = framing_fields(fr);
    let via = via_field(cfg);
    let fs = o.head.fields;
    assert(fs == k + frs + seq![via]);
    lemma_kept(all, all);
    // every forwarded line fits
    assert forall|i: int| 0 <= i < fs.len() implies (#[trigger] fs[i]).name.len() + 2 + fs[i].value.len() <= max by {
        lemma_out_field(r.head, cfg, i);
        if i < k.len() {
            let j = choose|j: int| 0 <= j < all.len() && all[j] == k[i];
            assert(all[j].name.len() + 1 + all[j].value.len() <= inl.max_line_len);
        } else if i < k.len() + frs.len() {
            match fr {
                Framing::ContentLength(n) => {
                    assert(n <= bl.max_content_length);
                    lemma_pow10_20();
                    lemma_decimal_digits_len(n, 20);
                    assert(fs[i] == Field { name: name_content_length(), value: decimal_digits(n) });
                },
                _ => {},
            }
        }
    }
    // the request-line
    let rl = o.head.method + seq![SP] + o.head.target + seq![SP] + http_version_1_1();
    lemma_version_literal();
    assert(rl.len() <= inl.max_line_len);
    lemma_sw_short(rl, max);
    lemma_sf_lines(fs, max);
    lemma_sw_join(rl, serialize_fields(fs) + crlf(), max);
    let ob = serialize_request_head(o.head);
    assert(ob =~= rl + crlf() + (serialize_fields(fs) + crlf()));
    assert(sw(ob, max));
    // the number of fields
    assert(fs.len() <= all.len() + 2);
    // the length
    lemma_sf_append(k + frs, seq![via]);
    lemma_sf_append(k, frs);
    lemma_sf_one(via);
    lemma_sf_kept_len(all, all);
    assert(via.value.len() == 4 + p);
    match fr {
        Framing::ContentLength(n) => {
            lemma_pow10_20();
            lemma_decimal_digits_len(n, 20);
            lemma_sf_one(Field { name: name_content_length(), value: decimal_digits(n) });
        },
        Framing::Chunked => {
            lemma_sf_one(Field { name: name_transfer_encoding(), value: coding_chunked() });
        },
        _ => {
            assert(serialize_fields(frs).len() == 0);
        },
    }
    assert(serialize_fields(frs).len() <= 38);
    assert(ob.len() <= out.max_head_len);
    crate::theorems::prove_thm_serialize_correct();
    assert(wire_request_head(ob, o.head));
}

/// T2 for one message.
pub proof fn lemma_emit_wire(cfg: ProxyConfigView, x: Seq<u8>, r: Request, o: Request, pieces: Seq<Seq<u8>>, out: Limits)
    requires
        proxy_config_wf(cfg),
        out_limits_ok(cfg, out),
        wire_request(x, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        concat(pieces) == r.body,
    ensures
        wire_request(emit_request(o, pieces, cfg.body_limits), o, out, cfg.body_limits),
{
    lemma_forwarded(cfg, x, r, o, pieces);
    lemma_out_accepts(cfg, x, r, o, pieces, out);
    let hb = serialize_request_head(o.head);
    let bb = serialize_body(request_framing(o.head, cfg.body_limits), pieces, o.trailers);
    assert(emit_request(o, pieces, cfg.body_limits) == hb + bb);
}

} // verus!
