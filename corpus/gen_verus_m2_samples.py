# Generates core/src/adversarial/m2_samples.rs from the raw corpus files (M2 classes).
# Usage (from the repo root):  python3 -I corpus/gen_verus_m2_samples.py . > core/src/adversarial/m2_samples.rs
# Companion of corpus/gen_verus_samples.py (M1). Every emitted lemma is checked by Verus;
# this script is not trusted. It decides only WHICH lemma to call for a sample.
import sys, os, glob
ROOT = sys.argv[1]
C = os.path.join(ROOT, 'corpus/attacks')
MAXLIT = 80
HEX = b'0123456789abcdefABCDEF'
TCHAR = set(b"!#$%&'*+-.^_`|~0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")

def lit(bs):
    if len(bs) == 0:
        return "    Seq::<u8>::empty()"
    chunks = []
    for i in range(0, len(bs), 16):
        chunks.append("seq![" + ", ".join(f"{b}u8" for b in bs[i:i+16]) + "]")
    return "    " + "\n        + ".join(chunks)

def cases(a, b):
    """explicit case split of an index i over a..b-1 (literal lookups need a concrete index)"""
    if b <= a: return ""
    return " else ".join(f"if i == {k} {{\n            }}" for k in range(a, b))

def one(bs):
    return "seq![" + ", ".join(f"{b}u8" for b in bs) + "]"

def show(bs):
    r = ""
    for b in bs:
        if b == 13: r += "<CR>"
        elif b == 10: r += "<LF>"
        elif b == 9: r += "<HT>"
        elif b == 32: r += " "
        elif 33 <= b < 127 and b != 92: r += chr(b)
        else: r += "<%02X>" % b
    return r

def ident(cls, path):
    base = os.path.basename(path)[:-5].replace('-', '_')
    return f"{cls.lower()}_{base}"

def body_of(bs):
    i = bs.find(b"\r\n\r\n")
    assert i >= 0
    return bs[i+4:]

def field_value(bs, name):
    """value (OWS stripped, as M1 delivers it) of the LAST field line with this name"""
    head = bs[:bs.find(b"\r\n\r\n")].split(b"\r\n")[1:]
    v = None
    for l in head:
        if l.lower().startswith(name.lower() + b":"):
            v = l[len(name)+1:].strip(b" \t")
    assert v is not None
    return v

out = []
unsupported = []

# ------------------------------------------------------------------ chunked body samples
def chunk_sample(cls, path, limit_ok=True):
    name = "b_" + ident(cls, path)
    full = body_of(open(path, 'rb').read())
    L = full[:MAXLIT]
    src = os.path.relpath(path, ROOT)
    steps = []
    req = None
    o = 0
    dcur = "d"
    why = None
    while True:
        j = o
        while j < len(L) and L[j] in HEX: j += 1
        if j >= len(L): return unsupported.append((src, "size digits run to the end of the literal"))
        steps.append(f"assert forall|i: int| {o} <= i < {j} implies is_hexdig(#[trigger] s[i]) by {{\n            assert(s[i] == lit[i]);\n            {cases(o, j)}\n        }}")
        steps.append(f"assert(s[{o}] == lit[{o}] && s[{j}] == lit[{j}]);")
        if j + 1 < len(L): steps.append(f"assert(s[{j+1}] == lit[{j+1}]);")
        steps.append(f"lemma_stream_step(s, {o}, n, {dcur}, t, limits, {j});")
        if j == o: why = f"octet {o} (0x{L[o]:02X}) is where a chunk-size must start and is not a hex digit"; break
        if j - o > 16: why = f"the chunk-size at {o} has {j-o} digits"; break
        if L[o] == 0x30 and j > o + 1: why = f"the chunk-size at {o} has a leading zero"; break
        if L[j] != 13: why = f"the chunk-size at {o} is followed by 0x{L[j]:02X}, not CR"; break
        if j + 1 >= len(L): return unsupported.append((src, "CR at the end of the literal"))
        if L[j+1] != 10: why = f"the CR after the chunk-size at {o} is followed by 0x{L[j+1]:02X}, not LF"; break
        if L[o] == 0x30:
            # end of the body: "0" CRLF trailer-section CRLF
            e = f"s.subrange({o}, n)"
            p = o + 3
            if p >= len(L): return unsupported.append((src, "literal ends at the trailer section"))
            if L[p] == 13: return unsupported.append((src, "accepted or incomplete: empty trailer section"))
            if L[p] not in TCHAR:
                steps.append(f"let e = {e};")
                steps.append(f"let h = lemma_a18_end_is_head(e, t);")
                steps.append(f"lemma_a18_trailer_octets(e, t, 3);")
                steps.append(f"assert(e[3] == lit[{p}]);")
                why = f"the trailer section starts at {p} with 0x{L[p]:02X}, which is neither a tchar nor the final CR"
                break
            # scan the first trailer line
            q = p; kind = None
            while q < len(L):
                x = L[q]
                if x == 58: break
                if x in (32, 9): kind = 'ws'; break
                if x == 13: kind = 'colonless'; break
                if x not in TCHAR: return unsupported.append((src, "odd octet in a trailer name"))
                q += 1
            if q >= len(L): return unsupported.append((src, "trailer name runs to the end of the literal"))
            if kind is None:
                # the first line has a colon: look for a bad octet anywhere after it
                q += 1
                while q < len(L):
                    x = L[q]
                    if (x < 32 and x not in (9, 10, 13)) or x == 127: kind = 'ctl'; break
                    if x == 10 and L[q-1] != 13: kind = 'barelf'; break
                    if x in (32, 9) and L[q-1] == 10: kind = 'fold'; break
                    if x == 13 and q + 1 < len(L) and L[q+1] != 10: return unsupported.append((src, "bare CR in trailer"))
                    if L[q-3:q+1] == b"\r\n\r\n": return unsupported.append((src, "accepted by M2: well-formed trailer section"))
                    q += 1
                if kind is None: return unsupported.append((src, "incomplete, not malformed: no defect within the literal"))
            if L.find(b"\r\n\r\n", o, q + 1) != -1 and L.find(b"\r\n\r\n", o, q+1) < q - 3:
                return unsupported.append((src, "CRLF CRLF before the defect"))
            steps.append(f"assert(find_end_in({name}(), {o}, {q-3}) == -1) by (compute_only);")
            steps.append(f"lemma_end_reaches(lit, ext, {o}, n, t, {q});")
            if kind in ('ws', 'colonless'):
                fb = L.find(b":", p); fb = len(L) if fb < 0 else fb
                steps.append(f"assert(find_byte({name}(), COLON, {p}) == {fb}) by (compute_only);")
                steps.append(f"lemma_trailer_line1(lit, ext, {o}, n, t, {q});")
                why = (f"the first trailer line (at {p}) has {'SP' if L[q]==32 else 'HTAB'} at {q}, before any colon" if kind == 'ws'
                       else f"the first trailer line (at {p}) ends at {q} without a colon")
            else:
                steps.append(f"let e = {e};")
                steps.append(f"lemma_a18_trailer_octets(e, t, {q - o});")
                steps.append(f"assert(e[{q-o}] == lit[{q}] && e[{q-o-1}] == lit[{q-1}]);")
                why = {'ctl': f"octet {q} of the trailer section is the control octet 0x{L[q]:02X}",
                       'barelf': f"octet {q} of the trailer section is a bare LF",
                       'fold': f"the trailer line at {q} starts with whitespace (obs-fold)"}[kind]
            break
        K = int(L[o:j].decode(), 16)
        steps.append(f"assert(s.subrange({o}, {j}) =~= {one(L[o:j])});")
        steps.append(f"assert(hex_value({one(L[o:j])}) == {K}) by (compute_only);")
        p = j + 2 + K
        if p + 1 >= len(full) or K > 4096:
            req = K
            why = f"the chunk-size at {o} is {K}, above the content limit (the lemma assumes max_content_length < {K})"
            break
        if p + 1 >= len(L): return unsupported.append((src, "chunk-data runs past the literal"))
        steps.append(f"assert(s[{p}] == lit[{p}] && s[{p+1}] == lit[{p+1}]);")
        if L[p] != 13 or L[p+1] != 10:
            why = f"the {K} octets of chunk-data that start at {j+2} are followed by 0x{L[p]:02X} 0x{L[p+1]:02X}, not CR LF"
            break
        o = p + 2
        dcur = f"{dcur}.subrange({K}, {dcur}.len() as int)"
    doc = f"/// {cls} sample `{name}`: the message body of {src}"
    doc += f" (first {len(L)} of {len(full)} octets):\n" if len(full) > len(L) else f" ({len(L)} octets):\n"
    sh = show(L)
    for i in range(0, len(sh), 90):
        doc += f"///   {sh[i:i+90]}\n"
    o_ = doc + f"pub open spec fn {name}() -> Seq<u8> {{\n{lit(L)}\n}}\n\n"
    o_ += f"/// Refused: {why}. No prefix of these octets, however they are\n/// continued, is a chunked body"
    o_ += (" under such limits.\n" if req is not None else " under any limits.\n")
    o_ += f"pub proof fn sample_{name[2:]}(limits: BodyLimits)\n"
    if req is not None:
        o_ += f"    requires\n        limits.max_content_length < {req},\n"
    o_ += f"    ensures\n        no_chunked_prefix({name}(), limits),\n        doomed(Framing::Chunked, limits, {name}()),\n{{\n"
    o_ += f"    let lit = {name}();\n"
    o_ += "    assert forall|ext: Seq<u8>, n: int, d: Seq<u8>, t: Seq<Field>| 0 <= n <= (lit + ext).len() implies !#[trigger] wire_chunked_body(\n        (lit + ext).subrange(0, n),\n        d,\n        t,\n        limits,\n    ) by {\n"
    o_ += "        let s = lit + ext;\n        if wire_chunked_body(s.subrange(0, n), d, t, limits) {\n"
    for st in steps:
        o_ += "            " + st.replace("\n        ", "\n            ") + "\n"
    o_ += "        }\n    }\n    lemma_no_prefix_doomed(lit, limits);\n}\n\n"
    out.append(o_)

# ------------------------------------------------------------------ framing value samples
te_pos, te_neg, cl_pos, cl_neg, cl_big = [], [], [], [], []
def te_value(cls, path):
    v = field_value(open(path, 'rb').read(), b"Transfer-Encoding")
    n = "v_" + ident(cls, path)
    src = os.path.relpath(path, ROOT)
    out.append(f"/// {cls}: the Transfer-Encoding value of {src} as M1 delivers it (OWS stripped):  {show(v)}\npub open spec fn {n}() -> Seq<u8> {{\n{lit(v)}\n}}\n\n")
    (te_pos if v.lower() == b"chunked" else te_neg).append((n, v))

def cl_value(cls, path):
    v = field_value(open(path, 'rb').read(), b"Content-Length")
    n = "v_" + ident(cls, path)
    src = os.path.relpath(path, ROOT)
    out.append(f"/// {cls}: the Content-Length value of {src} as M1 delivers it (OWS stripped):  {show(v)}\npub open spec fn {n}() -> Seq<u8> {{\n{lit(v)}\n}}\n\n")
    canon = v.isdigit() and v.isascii() and (len(v) == 1 or v[0] != 0x30)
    if not canon: cl_neg.append((n, v))
    elif int(v) > 2**64 - 1: cl_big.append((n, v))
    else: cl_pos.append((n, v))

for f in sorted(glob.glob(C + "/A11-*/1[4-8]-*.http")): chunk_sample("A11", f)
for f in sorted(glob.glob(C + "/A13-*/*.http")): chunk_sample("A13", f)
for f in sorted(glob.glob(C + "/A14-*/*.http")): chunk_sample("A14", f)
for f in sorted(glob.glob(C + "/A18-*/*.http")): chunk_sample("A18", f)
for f in sorted(glob.glob(C + "/A03-*/*.http")): te_value("A03", f)
for f in sorted(glob.glob(C + "/A04-*/*.http")):
    b = os.path.basename(f)[:2]
    if b in ("08", "09", "10", "11", "12", "13"): te_value("A04", f)
for f in sorted(glob.glob(C + "/A06-*/*.http")): te_value("A06", f)
for f in sorted(glob.glob(C + "/A07-*/0[5-7]-*.http")): cl_value("A07", f)
for f in sorted(glob.glob(C + "/A08-*/*.http")): cl_value("A08", f)

s = "/// A03, A04 (plain OWS around the value, stripped by M1, D-013): these values ARE `chunked`.\n"
s += "/// With `lemma_a03_chunked_any_case`: a head whose only framing field has one of them is Chunked.\n"
s += "pub proof fn samples_te_values_chunked()\n    ensures\n"
for n, v in te_pos: s += f"        eq_ignore_case({n}(), coding_chunked()),\n"
s += "{\n    let c = coding_chunked();\n"
for n, v in te_pos:
    s += f"    assert forall|i: int| 0 <= i < 7 implies ascii_lower(#[trigger] {n}()[i]) == ascii_lower(c[i]) by {{\n"
    s += "        if i == 0 {\n        } else if i == 1 {\n        } else if i == 2 {\n        } else if i == 3 {\n        } else if i == 4 {\n        } else if i == 5 {\n        } else {\n        }\n    }\n"
s += "}\n\n"
s += "/// A03 (near misses), A04 (inner whitespace, NBSP), A06 (lists): these values are NOT `chunked`.\n"
s += "/// With `lemma_a03_te_not_chunked_invalid`: every head with a Transfer-Encoding line carrying one of them is Invalid.\n"
s += "pub proof fn samples_te_values_not_chunked()\n    ensures\n"
for n, v in te_neg: s += f"        !eq_ignore_case({n}(), coding_chunked()),\n"
s += "{\n"
for n, v in te_neg:
    assert len(v) != 7
    s += f"    assert({n}().len() == {len(v)});\n    lemma_te_value_shapes({n}());\n"
s += "}\n\n"
s += "/// A07 (comma lists), A08: these values are not canonical decimal numbers.\n"
s += "/// With `lemma_a08_bad_cl_invalid`: every head with a Content-Length line carrying one of them is Invalid.\n"
s += "pub proof fn samples_cl_values_malformed()\n    ensures\n"
for n, v in cl_neg: s += f"        !is_content_length_value({n}()),\n"
s += "{\n"
for n, v in cl_neg:
    if len(v) == 0:
        s += f"    assert({n}().len() == 0);\n"
    else:
        k = next((i for i, x in enumerate(v) if not (48 <= x <= 57)), None)
        if k is not None:
            s += f"    assert(!is_digit({n}()[{k}]));\n"
        else:
            s += f"    assert({n}().len() >= 2 && {n}()[0] == 0x30);\n"
s += "}\n\n"
s += "/// A08 (overflow): canonical decimal numbers above 2^64 - 1, so above every `max_content_length`.\n"
s += "/// With `lemma_a08_bad_cl_invalid`: Invalid under every limits. Nothing wraps: the value is a `nat`.\n"
s += "pub proof fn samples_cl_values_above_u64()\n    ensures\n"
for n, v in cl_big: s += f"        decimal_value({n}()) == {int(v)},\n        decimal_value({n}()) > u64::MAX,\n"
s += "{\n"
for n, v in cl_big: s += f"    assert(decimal_value({n}()) == {int(v)}) by (compute_only);\n"
s += "}\n\n"
s += "/// A08: canonical decimal numbers that fit a u64. They are accepted exactly when the limit allows\n"
s += "/// (`lemma_a08_good_cl`, `lemma_a08_bad_cl_invalid`); the value is exact, never truncated to 32 bits.\n"
s += "pub proof fn samples_cl_values_numbers()\n    ensures\n"
for n, v in cl_pos: s += f"        is_content_length_value({n}()) && decimal_value({n}()) == {int(v)},\n"
s += "{\n"
for n, v in cl_pos:
    s += f"    assert(decimal_value({n}()) == {int(v)}) by (compute_only);\n"
    s += f"    assert({n}().len() == {len(v)});\n"
    s += f"    assert forall|i: int| 0 <= i < {len(v)} implies is_digit(#[trigger] {n}()[i]) by {{\n        " + cases(0, len(v)).replace("\n            ", "\n        ") + "\n    }\n"
s += "}\n\n"
out.append(s)

HEADER = open(os.path.join(ROOT, 'corpus/m2_samples_header.rs.txt')).read()
print(HEADER + "".join(out).rstrip("\n") + "\n\n} // verus!")
for u in unsupported:
    print("NOT GENERATED:", u, file=sys.stderr)
