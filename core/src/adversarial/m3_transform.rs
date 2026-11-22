//! Adversarial review of M3, part 3: the head transformation (target.rs, transform.rs) and the
//! attack classes A16 (absolute-form vs Host) and A17 (forwarding half), Connection options.
//! - A16: general rejection lemmas (authority differs from Host; userinfo), the general shape
//!   of every accepted head (one Host, forwarded unchanged; absolute-form agrees with it up to
//!   case), corpus samples A16/01, 02, 03 rejected and A16/05 (case only) accepted.
//! - A17: for ANY accepted request with a Content-Length body (any method), the proxy writes
//!   exactly one message, `content-length: n` + the n client octets, read as one message by every
//!   strict and every lenient recipient.
//! - Connection options naming CL / TE / Host / Via (any case, `_` look-alikes): rejected.
//! - Hop-by-hop look-alikes (`Proxy_Authorization`, `Keep_Alive`, `Max_Forwards`): rejected
//!   since D-067 (`closed_hop_lookalikes_rejected`).
//! - Witnesses of what IS forwarded: client-supplied `X-Forwarded-Host`; targets and authorities
//!   that are accepted although they are routing hazards (`//host/x`, `/..`, `%00`, `%2F`,
//!   `0x7f.1`, `2130706433`, port `99999`, `-`, `a.`).
//! Proof obligations only.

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
use crate::spec::recipient::*;
#[allow(unused_imports)]
use crate::spec::theorems_m3::*;
#[allow(unused_imports)]
use crate::spec::sanity_m3::*;
#[allow(unused_imports)]
use crate::theorems_m3::*;
#[allow(unused_imports)]
use super::m3_chain::*;

verus! {

// =================================================================== A16

/// A16, general: an absolute-form target whose authority differs (beyond ASCII case) from the
/// single Host value is rejected -- different host, different or missing port, trailing dot.
pub proof fn lemma_a16_mismatch_rejected(head: RequestHead, cfg: ProxyConfigView)
    requires
        !is_origin_form(head.target),
        field_values(head.fields, n_host()).len() == 1,
        !eq_ignore_case(abs_authority(head.target), field_values(head.fields, n_host())[0]),
    ensures
        transform_request_head(head, cfg) is None,
{
}

/// A16, general: a target whose authority holds "@" (userinfo, `http://a@b/`) is rejected,
/// whatever Host says.
pub proof fn lemma_a16_userinfo_rejected(head: RequestHead, cfg: ProxyConfigView, k: int)
    requires
        !is_origin_form(head.target),
        0 <= k < abs_authority(head.target).len(),
        abs_authority(head.target)[k] == 0x40,
    ensures
        transform_request_head(head, cfg) is None,
{
    assert(!is_authority(abs_authority(head.target))) by {
        let a = abs_authority(head.target);
        assert(!(is_alpha(a[k]) || is_digit(a[k]) || a[k] == 0x2D || a[k] == 0x2E || a[k] == 0x3A));
    }
}

/// A16, CLOSURE: the shape of every accepted head. There is exactly one Host line, its value
/// `hv` is an accepted authority, the forwarded head carries exactly that Host value (and no
/// other); an origin-form target is forwarded unchanged; otherwise the target is the
/// restricted absolute-form whose authority equals `hv` up to ASCII case, and the forwarded
/// target is its path and query. So the upstream never sees two candidate authorities.
pub proof fn closed_a16_accepted_shape(head: RequestHead, cfg: ProxyConfigView, h2: RequestHead)
    requires
        transform_request_head(head, cfg) == Some(h2),
    ensures
        field_values(head.fields, n_host()).len() == 1,
        is_authority(field_values(head.fields, n_host())[0]),
        field_values(h2.fields, n_host()) == field_values(head.fields, n_host()),
        is_origin_form(head.target) ==> h2.target == head.target,
        !is_origin_form(head.target) ==> is_absolute_form(head.target) && eq_ignore_case(
            abs_authority(head.target),
            field_values(head.fields, n_host())[0],
        ) && h2.target == origin_target(head.target),
        h2.method == head.method,
{
    prove_thm_transform_clean();
    assert(transform_request_head(head, cfg) matches Some(h) && h == h2);
}

/// "Host"
pub open spec fn n_host_cap() -> Seq<u8> { seq![b'H', b'o', b's', b't'] }

/// A head GET <t> with the single field "Host: <hv>".
pub open spec fn get_host(t: Seq<u8>, hv: Seq<u8>) -> RequestHead {
    RequestHead { method: s_get(), target: t, fields: seq![f_host(hv)] }
}

/// field_values of the one-field list [Host: hv] for "host".
pub proof fn lemma_one_host(hv: Seq<u8>)
    ensures
        field_values(seq![f_host(hv)], n_host()) == seq![hv],
{
    let x = f_host(hv);
    lemma_fields4(x, x, x, x, n_host(), seq![x]);
    assert(eq_ignore_case(x.name, n_host()));
    assert(field_values(seq![x], n_host()) =~= seq![hv]);
}

/// "victim.example"
pub open spec fn s_victim() -> Seq<u8> {
    seq![b'v', b'i', b'c', b't', b'i', b'm', b'.', b'e', b'x', b'a', b'm', b'p', b'l', b'e']
}

/// "http://evil.example/"  (corpus A16/01)
pub open spec fn s_a16_01() -> Seq<u8> {
    http_prefix() + seq![b'e', b'v', b'i', b'l', b'.', b'e', b'x', b'a', b'm', b'p', b'l', b'e', b'/']
}

/// "http://victim.example:8080/"  (corpus A16/02)
pub open spec fn s_a16_02() -> Seq<u8> {
    http_prefix() + s_victim() + seq![b':', b'8', b'0', b'8', b'0', b'/']
}

/// "http://victim.example@evil.example/"  (corpus A16/03)
pub open spec fn s_a16_03() -> Seq<u8> {
    http_prefix() + s_victim() + seq![b'@', b'e', b'v', b'i', b'l', b'.', b'e', b'x', b'a', b'm', b'p', b'l', b'e', b'/']
}

/// "http://LOCALHOST/" and "localhost"  (corpus A16/05)
pub open spec fn s_localhost_uc() -> Seq<u8> {
    seq![b'L', b'O', b'C', b'A', b'L', b'H', b'O', b'S', b'T']
}

pub open spec fn s_localhost() -> Seq<u8> {
    seq![b'l', b'o', b'c', b'a', b'l', b'h', b'o', b's', b't']
}

pub open spec fn s_a16_05() -> Seq<u8> {
    http_prefix() + s_localhost_uc() + seq![b'/']
}

/// Samples A16/01 (other host), A16/02 (port added), A16/03 (userinfo) with "Host:
/// victim.example": all rejected.
pub proof fn samples_a16_rejected()
    ensures
        transform_request_head(get_host(s_a16_01(), s_victim()), cfg()) is None,
        transform_request_head(get_host(s_a16_02(), s_victim()), cfg()) is None,
        transform_request_head(get_host(s_a16_03(), s_victim()), cfg()) is None,
{
    lemma_one_host(s_victim());
    // 01: authority "evil.example" (12 octets) vs 14 octets
    let t1 = s_a16_01();
    let u1 = after_scheme(t1);
    assert(u1 =~= seq![b'e', b'v', b'i', b'l', b'.', b'e', b'x', b'a', b'm', b'p', b'l', b'e', b'/']);
    lemma_authority_at(u1, 12);
    assert(abs_authority(t1).len() == 12);
    assert(t1[0] == b'h');
    lemma_a16_mismatch_rejected(get_host(t1, s_victim()), cfg());
    // 02: authority "victim.example:8080" (19 octets)
    let t2 = s_a16_02();
    let u2 = after_scheme(t2);
    assert(u2 =~= s_victim() + seq![b':', b'8', b'0', b'8', b'0', b'/']);
    lemma_authority_at(u2, 19);
    assert(abs_authority(t2).len() == 19);
    assert(t2[0] == b'h');
    lemma_a16_mismatch_rejected(get_host(t2, s_victim()), cfg());
    // 03: authority "victim.example@evil.example", "@" at 14
    let t3 = s_a16_03();
    let u3 = after_scheme(t3);
    assert(u3 =~= s_victim() + seq![b'@', b'e', b'v', b'i', b'l', b'.', b'e', b'x', b'a', b'm', b'p', b'l', b'e', b'/']);
    lemma_authority_at(u3, 27);
    assert(abs_authority(t3)[14] == 0x40);
    assert(t3[0] == b'h');
    lemma_a16_userinfo_rejected(get_host(t3, s_victim()), cfg(), 14);
}

/// Sample A16/05: "GET http://LOCALHOST/" with "Host: localhost" -- the case-only difference
/// passes the agreement check (RFC 3986 §3.2.2: host is case-insensitive). By
/// `closed_a16_accepted_shape` the forwarded request is "GET /" with "Host: localhost" (the
/// received Host spelling, not the target's). Harmless for routing on a case-insensitive
/// comparison; a back-end that routes or authorises on the exact octets of Host sees only
/// "localhost".
pub proof fn sample_a16_05_case_only()
    ensures
        is_absolute_form(s_a16_05()),
        !is_origin_form(s_a16_05()),
        eq_ignore_case(abs_authority(s_a16_05()), s_localhost()),
        origin_target(s_a16_05()) == seq![b'/'],
{
    let t = s_a16_05();
    let u = after_scheme(t);
    assert(u =~= s_localhost_uc() + seq![b'/']);
    lemma_authority_at(u, 9);
    assert(abs_authority(t) =~= s_localhost_uc());
    assert(abs_path_query(t) =~= seq![b'/']);
    assert(t.subrange(0, 7) =~= http_prefix());
    assert(is_path_query(seq![b'/']));
    assert(is_authority(s_localhost_uc()));
    assert(eq_ignore_case(s_localhost_uc(), s_localhost()));
}

// =================================================================== Connection (D-039, D-053)

/// General: a Connection option that is Content-Length, Transfer-Encoding, Host or Via in any
/// letter case, or a "_" look-alike of them, rejects the request.
pub proof fn lemma_connection_refused(head: RequestHead, cfg: ProxyConfigView, i: int)
    requires
        0 <= i < conn_options(head.fields).len(),
        refused_option(conn_options(head.fields)[i]),
    ensures
        transform_request_head(head, cfg) is None,
{
    assert(!connection_ok(head.fields));
}

// =================================================================== A17 (forwarding half)

/// A17, general (any method: GET, HEAD, DELETE, OPTIONS, POST ...). For an accepted client
/// request `r` spelled `x` with framing Content-Length(n), whatever its body holds (a whole
/// second request, say): the forwarded head announces exactly Content-Length(n); the proxy
/// writes the canonical head followed by exactly the n client octets; every strict recipient
/// (any limits) reads that as ONE message with those octets as content, and so does every
/// lenient recipient. Method-dependent recipients: HEAD is accepted only with empty framing; since
/// D-104 a GET or DELETE may carry n > 0, and the connection then closes after the exchange
/// (m3_recipient `bodiless_methods_after_d104`, M4 `thm_get_delete_content_last`).
pub proof fn lemma_a17_forwarded_once(cfg: ProxyConfigView, x: Seq<u8>, r: Request, o: Request, n: nat)
    requires
        proxy_config_wf(cfg),
        wire_request(x, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        request_framing(r.head, cfg.body_limits) == Framing::ContentLength(n),
    ensures
        request_framing(o.head, cfg.body_limits) == Framing::ContentLength(n),
        framing_fields(request_framing(r.head, cfg.body_limits)) == seq![
            Field { name: name_content_length(), value: decimal_digits(n) },
        ],
        r.body.len() == n,
        emit_request(o, seq![r.body], cfg.body_limits) == serialize_request_head(o.head) + r.body,
        forall|bs2: Seq<Seq<u8>>, parsed: Seq<Request>, hl2: Limits, bl2: BodyLimits|
            #[trigger] wire_messages(emit_request(o, seq![r.body], cfg.body_limits), bs2, parsed, hl2, bl2) ==> bs2
                == seq![emit_request(o, seq![r.body], cfg.body_limits)] && parsed == seq![o] && o.body == r.body,
        forall|bs2: Seq<Seq<u8>>, bodies2: Seq<Seq<u8>>|
            #[trigger] lenient_messages(emit_request(o, seq![r.body], cfg.body_limits), bs2, bodies2) ==> bs2 == seq![
                emit_request(o, seq![r.body], cfg.body_limits),
            ] && bodies2 == seq![r.body],
{
    let bl = cfg.body_limits;
    let h2 = o.head;
    assert(transform_request_head(r.head, cfg) == Some(h2));
    prove_thm_transform_framing();
    assert(request_framing(h2, bl) == request_framing(r.head, bl));
    let (hb, bb) = choose|hb: Seq<u8>, bb: Seq<u8>|
        x == hb + bb && #[trigger] accepts(hb, r.head, cfg.head_limits) && #[trigger] wire_body(
            request_framing(r.head, bl),
            bl,
            bb,
            r.body,
            r.trailers,
        );
    assert(r.body.len() == n);
    lemma_concat_single(r.body);
    let em = emit_request(o, seq![r.body], bl);
    assert(em == serialize_request_head(h2) + r.body);
    let bs = seq![x];
    let reqs = seq![r];
    let outs = seq![o];
    let pieces = seq![seq![r.body]];
    lemma_concat_single(x);
    assert(wire_messages(concat(bs), bs, reqs, cfg.head_limits, bl)) by {
        assert(bs[0] == x && reqs[0] == r);
    }
    assert(proxy_maps(reqs, outs, cfg)) by {
        assert(reqs[0] == r && outs[0] == o);
    }
    assert(pieces_fit(reqs, pieces)) by {
        assert(pieces[0] == seq![r.body]);
    }
    let e = emits(outs, pieces, bl);
    assert(e[0] == em);
    assert(e =~= seq![em]);
    lemma_concat_single(em);
    prove_thm_no_smuggling_strict();
    prove_thm_no_smuggling_lenient();
    assert forall|bs2: Seq<Seq<u8>>, parsed: Seq<Request>, hl2: Limits, bl2: BodyLimits|
        #[trigger] wire_messages(em, bs2, parsed, hl2, bl2) implies bs2 == seq![em] && parsed == seq![o] && o.body
            == r.body by {
        assert(wire_messages(concat(e), bs2, parsed, hl2, bl2));
        assert(wire_messages(concat(bs), bs, reqs, cfg.head_limits, bl));
        assert(proxy_maps(reqs, outs, cfg));
        assert(pieces_fit(reqs, pieces));
    }
    assert forall|bs2: Seq<Seq<u8>>, bodies2: Seq<Seq<u8>>|
        #[trigger] lenient_messages(em, bs2, bodies2) implies bs2 == seq![em] && bodies2 == seq![r.body] by {
        assert(lenient_messages(concat(e), bs2, bodies2));
        assert(wire_messages(concat(bs), bs, reqs, cfg.head_limits, bl));
        assert(proxy_maps(reqs, outs, cfg));
        assert(pieces_fit(reqs, pieces));
        assert(bodies2.len() == 1);
        assert(bodies2[0] == r.body);
        assert(bodies2 =~= seq![r.body]);
    }
}

// =================================================================== what IS forwarded (semantics)

/// A field that is not dropped is forwarded (kept_fields is complete).
pub proof fn lemma_kept_complete(fs: Seq<Field>, all: Seq<Field>, i: int)
    requires
        0 <= i < fs.len(),
        !dropped_field(fs[i], all),
    ensures
        kept_fields(fs, all).contains(fs[i]),
    decreases fs.len(),
{
    if i == 0 {
        assert(kept_fields(fs, all) == seq![fs[0]] + kept_fields(fs.drop_first(), all));
        assert(kept_fields(fs, all)[0] == fs[0]);
    } else {
        let t = fs.drop_first();
        assert(t[i - 1] == fs[i]);
        lemma_kept_complete(t, all, i - 1);
        let k = kept_fields(t, all);
        let j = choose|j: int| 0 <= j < k.len() && k[j] == fs[i];
        if dropped_field(fs[0], all) {
            assert(kept_fields(fs, all) == k);
        } else {
            assert(kept_fields(fs, all) == seq![fs[0]] + k);
            assert(kept_fields(fs, all)[j + 1] == fs[i]);
        }
    }
}

/// "Proxy_Authorization"
pub open spec fn s_proxy_authz_us() -> Seq<u8> {
    seq![b'P', b'r', b'o', b'x', b'y', b'_', b'A', b'u', b't', b'h', b'o', b'r', b'i', b'z', b'a', b't', b'i', b'o', b'n']
}

/// "Keep_Alive"
pub open spec fn s_keep_alive_us() -> Seq<u8> {
    seq![b'K', b'e', b'e', b'p', b'_', b'A', b'l', b'i', b'v', b'e']
}

/// "Max_Forwards"
pub open spec fn s_max_forwards_us() -> Seq<u8> {
    seq![b'M', b'a', b'x', b'_', b'F', b'o', b'r', b'w', b'a', b'r', b'd', b's']
}

/// "X-Forwarded-Host"
pub open spec fn s_xfh() -> Seq<u8> {
    seq![b'X', b'-', b'F', b'o', b'r', b'w', b'a', b'r', b'd', b'e', b'd', b'-', b'H', b'o', b's', b't']
}

/// CLOSED (D-067; was `witness_hop_lookalikes_kept`). The fields "Proxy_Authorization",
/// "Keep_Alive", "Max_Forwards" fold to a special name ("_" read as "-") without being it, so any
/// head that carries one of them is rejected: a back-end in the CGI tradition can no longer be
/// handed a Proxy-Authorization, Keep-Alive or Max-Forwards the proxy did not treat (the
/// "Max_Forwards" route around the OPTIONS + Max-Forwards refusal of D-058 is closed too).
pub proof fn closed_hop_lookalikes_rejected(head: RequestHead, cfg: ProxyConfigView, i: int)
    requires
        0 <= i < head.fields.len(),
        head.fields[i].name == s_proxy_authz_us() || head.fields[i].name == s_keep_alive_us()
            || head.fields[i].name == s_max_forwards_us(),
    ensures
        eq_folded(s_proxy_authz_us(), n_proxy_authorization()),
        eq_folded(s_keep_alive_us(), n_keep_alive()),
        eq_folded(s_max_forwards_us(), n_max_forwards()),
        has_special_lookalike(head.fields),
        transform_request_head(head, cfg) is None,
{
    let a = s_proxy_authz_us();
    let k = s_keep_alive_us();
    let m = s_max_forwards_us();
    let nm = head.fields[i].name;
    assert(eq_folded(a, n_proxy_authorization()));
    assert(eq_folded(k, n_keep_alive()));
    assert(eq_folded(m, n_max_forwards()));
    assert(ascii_lower(a[5]) != ascii_lower(n_proxy_authorization()[5]));
    assert(!eq_ignore_case(a, n_proxy_authorization()));
    assert(ascii_lower(k[4]) != ascii_lower(n_keep_alive()[4]));
    assert(!eq_ignore_case(k, n_keep_alive()));
    assert(ascii_lower(m[3]) != ascii_lower(n_max_forwards()[3]));
    assert(!eq_ignore_case(m, n_max_forwards()));
    let t = if nm == a {
        n_proxy_authorization()
    } else if nm == k {
        n_keep_alive()
    } else {
        n_max_forwards()
    };
    assert(is_special_name(t));
    assert(eq_folded(head.fields[i].name, t) && !eq_ignore_case(head.fields[i].name, t));
    assert(has_special_lookalike(head.fields));
    assert(!request_acceptable(head, cfg));
}

/// WITNESS. A client-supplied "X-Forwarded-Host: evil" is forwarded unchanged (not
/// hop-by-hop, never dropped unless nominated). Frameworks that trust X-Forwarded-Host /
/// Forwarded from "the proxy" then see a second, client-chosen authority next to Host: the A16
/// confusion the Host checks were meant to remove, re-opened one header further.
pub proof fn witness_x_forwarded_host_kept(v: Seq<u8>, all: Seq<Field>)
    requires
        !nominated(all, s_xfh()),
    ensures
        !dropped_field(Field { name: s_xfh(), value: v }, all),
        !eq_ignore_case(s_xfh(), n_host()),
{
    let x = s_xfh();
    assert(x.len() == 16);
    assert(ascii_lower(x[0]) != ascii_lower(n_proxy_connection()[0]));
    assert(!eq_ignore_case(x, n_proxy_connection()));
    assert(!is_hop_by_hop_name(x));
    assert(!eq_ignore_case(x, name_content_length()));
}

/// "Proxy"
pub open spec fn s_proxy() -> Seq<u8> {
    seq![b'P', b'r', b'o', b'x', b'y']
}

/// "Transfer.Encoding"
pub open spec fn s_te_dot() -> Seq<u8> {
    seq![b'T', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'.', b'E', b'n', b'c', b'o', b'd', b'i', b'n', b'g']
}

/// WITNESS (httpoxy, CVE-2016-5385 family). A client "Proxy: http://evil" field is forwarded
/// unchanged; CGI-style back-ends expose it as HTTP_PROXY, which HTTP client libraries take as
/// their outbound proxy. Not framing; an M5 hardening item.
pub proof fn witness_httpoxy_kept(v: Seq<u8>, all: Seq<Field>)
    requires
        !nominated(all, s_proxy()),
    ensures
        !dropped_field(Field { name: s_proxy(), value: v }, all),
{
    let x = s_proxy();
    assert(ascii_lower(x[0]) != ascii_lower(n_keep_alive()[0]));
    assert(!is_hop_by_hop_name(x));
    assert(!eq_ignore_case(x, name_content_length()));
}

/// WITNESS (look-alike detection covers "_" only, D-039). "Transfer.Encoding" ("." is a tchar)
/// is not a framing look-alike, not hop-by-hop and not dropped: next to a Content-Length it is
/// forwarded unchanged, with the canonical "content-length". Every recipient in the T3/T4 models
/// ignores it; a recipient that folds "." (or any punctuation) to "-" would see TE + CL. No
/// such recipient is known to the reviewer; listed because the fold set is a modelling choice.
pub proof fn witness_dot_lookalike_kept(v: Seq<u8>, all: Seq<Field>)
    requires
        !nominated(all, s_te_dot()),
    ensures
        !is_framing_lookalike(Field { name: s_te_dot(), value: v }),
        !is_te_field(Field { name: s_te_dot(), value: v }),
        !dropped_field(Field { name: s_te_dot(), value: v }, all),
{
    let x = s_te_dot();
    assert(fold_name_octet(x[8]) != fold_name_octet(name_transfer_encoding()[8]));
    assert(!eq_folded(x, name_transfer_encoding()));
    assert(!eq_folded(x, name_content_length()));
    assert(ascii_lower(x[8]) != ascii_lower(name_transfer_encoding()[8]));
    assert(!eq_ignore_case(x, name_transfer_encoding()));
    assert(!is_hop_by_hop_name(x));
    assert(!eq_ignore_case(x, name_content_length()));
}

// =================================================================== targets (routing, for M5)

/// WITNESS (routing hazards accepted by `is_origin_form`, U-7; not smuggling): a network-path
/// look-alike "//e/x", dot-segments "/../x", a pct-encoded NUL "/%00", an encoded slash
/// "/%2F", an encoded CR LF in the query "/?%0D%0A". All are forwarded byte for byte (RFC 9110
/// §7.7 forbids changing them); an allowlist in M5 must match on the raw octets with these in
/// mind.
pub proof fn witness_odd_origin_forms()
    ensures
        is_origin_form(seq![b'/', b'/', b'e', b'/', b'x']),
        is_origin_form(seq![b'/', b'.', b'.', b'/', b'x']),
        is_origin_form(seq![b'/', b'%', b'0', b'0']),
        is_origin_form(seq![b'/', b'%', b'2', b'F']),
        is_origin_form(seq![b'/', b'?', b'%', b'0', b'D', b'%', b'0', b'A']),
{
    let s5 = seq![b'/', b'?', b'%', b'0', b'D', b'%', b'0', b'A'];
    assert(pct_encoded_at(s5, 2));
    assert(pct_encoded_at(s5, 5));
    assert forall|i: int| 0 <= i < s5.len() && s5[i] == 0x25 implies #[trigger] pct_encoded_at(s5, i) by {
        assert(i == 2 || i == 5);
    }
    let s3 = seq![b'/', b'%', b'0', b'0'];
    assert(pct_encoded_at(s3, 1));
    assert forall|i: int| 0 <= i < s3.len() && s3[i] == 0x25 implies #[trigger] pct_encoded_at(s3, i) by {
        assert(i == 1);
    }
    let s4 = seq![b'/', b'%', b'2', b'F'];
    assert(pct_encoded_at(s4, 1));
    assert forall|i: int| 0 <= i < s4.len() && s4[i] == 0x25 implies #[trigger] pct_encoded_at(s4, i) by {
        assert(i == 1);
    }
}

/// WITNESS (D-050 authority grammar is lexical only): accepted Host / authority values that
/// are not host names in any useful sense or are read as IPv4 addresses by inet_aton-style
/// resolvers: "-", "a." (trailing dot: a different name than "a" for this proxy, the same for
/// DNS), "0x7f.1" (127.0.0.1 for inet_aton), "2130706433" (127.0.0.1 as one decimal), and the
/// port "99999" (> 65535).
pub proof fn witness_odd_authorities()
    ensures
        is_authority(seq![b'-']),
        is_authority(seq![b'a', b'.']),
        is_authority(seq![b'0', b'x', b'7', b'f', b'.', b'1']),
        is_authority(seq![b'2', b'1', b'3', b'0', b'7', b'0', b'6', b'4', b'3', b'3']),
        is_authority(seq![b'a', b':', b'9', b'9', b'9', b'9', b'9']),
        !eq_ignore_case(seq![b'a', b'.'], seq![b'a']),
{
    let p = seq![b'a', b':', b'9', b'9', b'9', b'9', b'9'];
    assert forall|i: int, j: int| 0 <= i < j < p.len() && (#[trigger] p[i]) == 0x3A implies is_digit(#[trigger] p[j]) by {
        assert(i == 1);
    }
    let h = seq![b'0', b'x', b'7', b'f', b'.', b'1'];
    assert forall|i: int, j: int| 0 <= i < j < h.len() && (#[trigger] h[i]) == 0x3A implies is_digit(#[trigger] h[j]) by {
        assert(h[i] != 0x3A);
    }
    let d = seq![b'2', b'1', b'3', b'0', b'7', b'0', b'6', b'4', b'3', b'3'];
    assert forall|i: int, j: int| 0 <= i < j < d.len() && (#[trigger] d[i]) == 0x3A implies is_digit(#[trigger] d[j]) by {
        assert(d[i] != 0x3A);
    }
    let t = seq![b'a', b'.'];
    assert forall|i: int, j: int| 0 <= i < j < t.len() && (#[trigger] t[i]) == 0x3A implies is_digit(#[trigger] t[j]) by {
        assert(t[i] != 0x3A);
    }
}

} // verus!
