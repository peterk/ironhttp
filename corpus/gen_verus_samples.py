import sys, os
ADV = sys.argv[1]
C = os.path.join(ADV, 'corpus/attacks')
out = []
def lit(bs):
    # chunks of 16 octets joined with `+`: keeps every literal short (evaluation depth)
    chunks = []
    for i in range(0, len(bs), 16):
        chunks.append("seq![" + ", ".join(f"{b}u8" for b in bs[i:i+16]) + "]")
    return "    " + "\n        + ".join(chunks)
def show(bs):
    r = ""
    for b in bs:
        if b == 13: r += "<CR>"
        elif b == 10: r += "<LF>"
        elif b == 9: r += "<HT>"
        elif b == 32: r += "<SP>" if False else " "
        elif 33 <= b < 127 and b != 92: r += chr(b)
        else: r += "<%02X>" % b
    return r
def find_end(bs):
    i = bs.find(b"\r\n\r\n")
    return -1 if i < 0 else i + 4
def fb(bs, x, i):
    j = bs.find(bytes([x]), i)
    return len(bs) if j < 0 else j

def sample(name, cls, src, bs, kind, *a):
    N = find_end(bs)
    doc = f"/// {cls} sample `{name}` ({src}, {len(bs)} octets):\n"
    sh = show(bs)
    for i in range(0, len(sh), 90):
        doc += f"///   {sh[i:i+90]}\n"
    o = doc.rstrip("\n") + f"\npub open spec fn {name}() -> Seq<u8> {{\n{lit(bs)}\n}}\n\n"
    body = []
    if kind == 'noend':
        assert N == -1
        why = "it contains no CR LF CR LF at all"
        body.append(f"assert(find_end(s, 0) == -1) by (compute_only);")
    else:
        assert N > 0, name
        body.append(f"assert(find_end(s, 0) == {N}) by (compute_only);")
        body.append(f"let p = s.subrange(0, {N});")
        P = bs[:N]
        if kind == 'ctl':
            (i,) = a
            assert P[i] < 32 and P[i] not in (9, 10, 13) or P[i] == 127
            why = f"octet {i} is 0x{P[i]:02X}"
            body.append(f"assert(p[{i}] == {P[i]}u8);")
            body.append(f"lemma_a12_no_ctl(p, m, {i});")
        elif kind == 'bare':
            (i,) = a
            assert (P[i] == 13 and P[i+1] != 10) or (P[i] == 10 and P[i-1] != 13)
            why = f"octet {i} is a bare {'CR' if P[i]==13 else 'LF'}"
            body.append(f"assert(p[{i}] == {P[i]}u8);")
            if P[i] == 13: body.append(f"assert(p[{i+1}] == {P[i+1]}u8);")
            else: body.append(f"assert(p[{i-1}] == {P[i-1]}u8);")
            body.append(f"lemma_a11_no_bare_cr_lf(p, m, {i});")
        elif kind == 'fold':
            (i,) = a
            assert P[i] == 13 and P[i+1] == 10 and P[i+2] in (9, 32)
            why = f"CR LF at {i} is followed by {'SP' if P[i+2]==32 else 'HTAB'}"
            body.append(f"assert(p[{i}] == 13u8 && p[{i+1}] == 10u8 && p[{i+2}] == {P[i+2]}u8);")
            body.append(f"lemma_a10_no_obs_fold(p, m, {i});")
        elif kind == 'wsname':
            i, j = a
            assert P[i-1] == 10 and P[j] in (9, 32) and fb(P, 58, i) >= j
            why = f"the line starting at {i} has {'SP' if P[j]==32 else 'HTAB'} at {j}, before its first colon"
            body.append(f"assert(find_byte(s, COLON, {i}) == {fb(bs,58,i)}) by (compute_only);")
            body.append(f"lemma_no_colon_in_prefix(s, {N}, {i}, {j});")
            body.append(f"assert(p[{i-1}] == 10u8 && p[{j}] == {P[j]}u8);")
            body.append(f"lemma_a09_no_ws_before_colon(p, m, {i}, {j});")
        elif kind == 'badname':
            i, j = a
            assert P[i-1] == 10 and fb(P, 58, i) > j and P[j] not in (13, 10)
            why = f"the line starting at {i} has the non-tchar octet 0x{P[j]:02X} at {j}, before its first colon"
            body.append(f"assert(find_byte(s, COLON, {i}) == {fb(bs,58,i)}) by (compute_only);")
            body.append(f"lemma_no_colon_in_prefix(s, {N}, {i}, {j+1});")
            body.append(f"assert(p[{i-1}] == 10u8 && p[{j}] == {P[j]}u8);")
            body.append(f"lemma_name_octets_are_tchar(p, m, {i}, {j});")
        elif kind == 'colonless':
            i, e = a
            assert P[i-1] == 10 and P[e] == 13 and fb(P, 58, i) >= e and e > i
            why = f"the line {i}..{e} has no colon"
            body.append(f"assert(find_byte(s, COLON, {i}) == {fb(bs,58,i)}) by (compute_only);")
            body.append(f"lemma_no_colon_in_prefix(s, {N}, {i}, {e});")
            body.append(f"assert(p[{i-1}] == 10u8 && p[{e}] == 13u8);")
            body.append(f"lemma_no_colonless_line(p, m, {i}, {e});")
        elif kind == 'linestart':
            (i,) = a
            assert P[i-1] == 10 and i + 2 != N
            why = f"the line starting at {i} begins with the non-tchar octet 0x{P[i]:02X}"
            body.append(f"assert(p[{i-1}] == 10u8 && p[{i}] == {P[i]}u8);")
            body.append(f"lemma_every_field_line_has_name(p, m, {i});")
        elif kind == 'start':
            why = f"its first octet 0x{P[0]:02X} is not a tchar"
            body.append(f"assert(p[0] == {P[0]}u8);")
            body.append(f"lemma_head_starts_with_tchar(p, m);")
        elif kind in ('version', 'rlbyte', 'rlsp'):
            e = fb(bs, 13, 0)
            assert e < N
            body.append(f"assert(find_byte(s, CR, 0) == {e}) by (compute_only);")
            body.append(f"lemma_first_cr_of_prefix(s, {N}, {e});")
            if kind == 'version':
                why = f"the octets before the first CR (index {e}) are not SP \"HTTP/1.1\""
                if e >= 12:
                    ks = range(e - 9, e)
                    body.append("assert(" + " && ".join(f"p[{k}] == {P[k]}u8" for k in ks) + ");")
                    assert P[e-9:e] != b" HTTP/1.1"
                body.append(f"lemma_version_is_http_1_1(p, m, {e});")
            elif kind == 'rlbyte':
                (k,) = a
                assert k < e and not (33 <= P[k] <= 126 or P[k] == 32)
                why = f"octet {k} of the request-line is 0x{P[k]:02X}, neither VCHAR nor SP"
                body.append(f"assert(p[{k}] == {P[k]}u8);")
                body.append(f"lemma_a12_request_line_bytes(p, m, {e}, {k});")
            else:
                k1, k2, k3 = a
                assert k1 < k2 < k3 < e
                ok3 = P[k1] == 32 and P[k2] == 32 and P[k3] == 32
                ok2 = P[k1] == 32 and P[k1+1] == 32
                assert ok3 or ok2
                why = "its request-line has " + ("two adjacent SP" if ok2 else "three SP")
                body.append(f"assert(p[{k1}] == {P[k1]}u8 && p[{k1+1}] == {P[k1+1]}u8 && p[{k2}] == {P[k2]}u8 && p[{k3}] == {P[k3]}u8);")
                body.append(f"lemma_request_line_no_extra_sp(p, m, {e}, {k1}, {k2}, {k3});")
        else:
            raise Exception(kind)
    o += f"/// No prefix of `{name}` (in particular not the whole of it) is a head: {why}.\n"
    o += f"pub proof fn reject_{name}()\n    ensures\n        no_head_prefix({name}()),\n        forall|m: RequestHead| !wire_request_head({name}(), m),\n{{\n"
    o += f"    let s = {name}();\n"
    o += "    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {\n"
    o += "        if wire_request_head(s.subrange(0, n), m) {\n            lemma_head_end_is_find_end(s, n, m);\n"
    for l in body:
        if "compute_only" in l: l = l.replace("(s, ", "(" + name + "(), ")
        o += "            " + l + "\n"
    if kind != 'noend': o += "            assert(false);\n"
    o += "        }\n    }\n    lemma_no_head_prefix_whole(s);\n}\n\n"
    out.append(o)
    return (name, cls, src, why)

def corp(d, f): return open(os.path.join(C, d, f), 'rb').read()
rows = []
def cs(name, cls, d, f, kind, *a):
    rows.append(sample(name, cls, f"corpus/attacks/{d}/{f}", corp(d, f), kind, *a))
def own(name, cls, bs, kind, *a):
    rows.append(sample(name, cls, "reviewer's own", bs, kind, *a))

d='A09-space-before-colon'
b=corp(d,'01-cl-space.http'); i=b.find(b"Content"); cs('a09_cl_space','A09',d,'01-cl-space.http','wsname',i,b.find(b" :"))
b=corp(d,'02-cl-tab.http'); i=b.find(b"Content"); cs('a09_cl_tab','A09',d,'02-cl-tab.http','wsname',i,b.find(b"\t"))
b=corp(d,'05-host-space.http'); cs('a09_host_space','A09',d,'05-host-space.http','wsname',16,20)
b=corp(d,'06-x-tab.http'); cs('a09_x_tab','A09',d,'06-x-tab.http','wsname',b.find(b"X-Foo"),b.find(b"\t"))
b=corp(d,'08-space-in-name.http'); cs('a09_space_in_name','A09',d,'08-space-in-name.http','wsname',b.find(b"Foo"),b.find(b"Foo")+3)
b=corp(d,'09-no-colon.http'); cs('a09_no_colon','A09',d,'09-no-colon.http','colonless',b.find(b"Foo"),b.find(b"Foo")+3)
b=corp(d,'10-empty-name.http'); cs('a09_empty_name','A09',d,'10-empty-name.http','linestart',b.find(b"\n:")+1)
d='A10-obs-fold'
b=corp(d,'01-simple.http'); cs('a10_simple','A10',d,'01-simple.http','fold',b.find(b"\r\n "))
b=corp(d,'02-tab.http'); cs('a10_tab','A10',d,'02-tab.http','fold',b.find(b"\r\n\t"))
b=corp(d,'04-cl-folded-value.http'); cs('a10_cl_folded','A10',d,'04-cl-folded-value.http','fold',b.find(b"\r\n "))
b=corp(d,'06-after-request-line.http'); cs('a10_after_request_line','A10',d,'06-after-request-line.http','fold',14)
d='A11-bare-lf-cr'
cs('a11_all_lf','A11',d,'01-all-lf.http','noend')
cs('a11_lf_request_line','A11',d,'02-lf-request-line.http','bare',14)
cs('a11_lf_final','A11',d,'04-lf-final.http','noend')
cs('a11_all_cr','A11',d,'07-all-cr.http','noend')
cs('a11_cr_in_target','A11',d,'08-cr-in-target.http','bare',6)
cs('a11_crcrlf','A11',d,'11-crcrlf.http','noend')
cs('a11_leading_crlf','A11',d,'12-leading-crlf.http','start')
cs('a11_leading_lf','A11',d,'13-leading-lf.http','start')
d='A12-nul-ctl'
b=corp(d,'01-nul-in-value.http'); cs('a12_nul_in_value','A12',d,'01-nul-in-value.http','ctl',b.find(b"\0"))
b=corp(d,'02-nul-in-name.http'); cs('a12_nul_in_name','A12',d,'02-nul-in-name.http','ctl',b.find(b"\0"))
b=corp(d,'03-nul-in-target.http'); cs('a12_nul_in_target','A12',d,'03-nul-in-target.http','ctl',b.find(b"\0"))
b=corp(d,'04-nul-in-method.http'); cs('a12_nul_in_method','A12',d,'04-nul-in-method.http','ctl',b.find(b"\0"))
b=corp(d,'08-del-in-value.http'); cs('a12_del_in_value','A12',d,'08-del-in-value.http','ctl',b.find(b"\x7f"))
b=corp(d,'12-vt-in-name.http'); cs('a12_vt_in_name','A12',d,'12-vt-in-name.http','ctl',b.find(b"\x0b"))
b=corp(d,'13-del-in-target.http'); cs('a12_del_in_target','A12',d,'13-del-in-target.http','ctl',b.find(b"\x7f"))
b=corp(d,'14-obs-text-in-name.http'); cs('a12_obs_text_in_name','A12',d,'14-obs-text-in-name.http','badname',b.find(b"X-F"),b.find(b"\xf6"))
b=corp(d,'15-obs-text-in-target.http'); cs('a12_obs_text_in_target','A12',d,'15-obs-text-in-target.http','rlbyte',b.find(b"\xc3"))
b=corp(d,'16-tab-in-target.http'); cs('a12_tab_in_target','A12',d,'16-tab-in-target.http','rlbyte',b.find(b"\t"))
cs('a12_nul_before_request','A12',d,'17-nul-before-request.http','start')
# request-line and name shapes (reviewer's own)
own('rl_http_1_0','request-line', b"GET / HTTP/1.0\r\n\r\n", 'version')
own('rl_http_lowercase','request-line', b"GET / http/1.1\r\n\r\n", 'version')
own('rl_http_1_10','request-line', b"GET / HTTP/1.10\r\n\r\n", 'version')
own('rl_http_2','request-line', b"GET / HTTP/2\r\nA:b\r\n\r\n", 'version')
own('rl_no_version','request-line', b"GET /\r\nHost: a\r\n\r\n", 'version')
own('rl_double_sp','request-line', b"GET  / HTTP/1.1\r\n\r\n", 'rlsp', 3, 4, 6)
own('rl_three_words','request-line', b"GET /a b HTTP/1.1\r\n\r\n", 'rlsp', 3, 6, 8)
own('rl_htab_separator','request-line', b"GET\t/ HTTP/1.1\r\n\r\n", 'rlbyte', 3)
own('rl_leading_sp','request-line', b" GET / HTTP/1.1\r\n\r\n", 'start')
own('rl_empty_method','request-line', b" / HTTP/1.1\r\n\r\n\r\n", 'start')
own('rl_trailing_sp','request-line', b"GET / HTTP/1.1 \r\n\r\n", 'version')
own('name_vt_after_te','field-name', b"GET / HTTP/1.1\r\nTransfer-Encoding\x0b: chunked\r\n\r\n", 'ctl', 33)
own('name_nul_after_cl','field-name', b"GET / HTTP/1.1\r\nContent-Length\x00: 5\r\n\r\n", 'ctl', 30)
own('name_paren','field-name', b"GET / HTTP/1.1\r\nX(a): b\r\n\r\n", 'badname', 16, 17)
own('name_at_sign','field-name', b"GET / HTTP/1.1\r\nX@a: b\r\n\r\n", 'badname', 16, 17)
own('value_bare_cr','A11', b"GET / HTTP/1.1\r\nA: b\rc\r\n\r\n", 'bare', 20)

hdr = '''//! Concrete octet samples of the M1 attack classes, each proved to be refused: no prefix of
//! the sample is a head (so the whole sample is not a head either, and a streaming parser
//! can never answer Complete on it).
//!
//! GENERATED from corpus/attacks by the reviewer's script; octets are the raw file contents.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use super::m1_structure::*;
#[allow(unused_imports)]
use super::m1_attacks::*;
#[allow(unused_imports)]
use super::m1_sample_tools::*;

verus! {

'''
open(os.path.join(ADV,'core/src/adversarial/m1_samples.rs'),'w').write(hdr + "".join(out) + "} // verus!\n")
with open(os.path.join(ADV,'../gen/sample_rows.txt'),'w') as f:
    for r in rows: f.write(" | ".join(r) + "\n")
print(len(rows), "samples")
