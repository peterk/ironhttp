//! What the proxy does to one request: accept or reject it, and the request it forwards.
//! Sources: RFC 9110 §5.6.1 (lists), §7.2 (Host), §7.6.1 (Connection), §7.6.2 (Max-Forwards),
//! §7.6.3 (Via), §7.8 (Upgrade), §6.5 (trailers), §9.3.6 (CONNECT), §9.3.8 (TRACE),
//! §10.1.1 (Expect, 100-continue), §10.1.4 (TE), §11.7 (Proxy-*), §9.3.1, §9.3.2, §9.3.5 (content on
//! GET/HEAD/DELETE); RFC 9112 §3.2, §6.1, §6.3, §7.1.3, §9.6.
//!
//! `transform_request_head(head, cfg)` is None when the proxy rejects the request, and otherwise
//! the head it forwards:
//!   method          unchanged
//!   request-target  origin-form (`origin_target`)
//!   fields          the received fields that are not dropped (`dropped_field`), unchanged and in
//!                   the received order; then the one framing field (`framing_fields`); then
//!                   one "via" field (`via_field`).
//! The body is forwarded unchanged; trailer fields are dropped (`proxy_request`, D-057).

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::limits::*;
#[allow(unused_imports)]
use super::body_limits::*;
#[allow(unused_imports)]
use super::framing::*;
#[allow(unused_imports)]
use super::request::*;
#[allow(unused_imports)]
use super::target::*;

verus! {

// ------------------------------------------------------------------ names (lower case)

/// "host" (RFC 9110 §7.2)
pub open spec fn n_host() -> Seq<u8> { seq![b'h', b'o', b's', b't'] }
/// "connection" (RFC 9110 §7.6.1)
pub open spec fn n_connection() -> Seq<u8> { seq![b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n'] }
/// "keep-alive" (RFC 9110 §7.6.1, RFC 2068 §19.7.1)
pub open spec fn n_keep_alive() -> Seq<u8> { seq![b'k', b'e', b'e', b'p', b'-', b'a', b'l', b'i', b'v', b'e'] }
/// "proxy-connection" (RFC 9110 §7.6.1, RFC 9112 Appendix C.2.2)
pub open spec fn n_proxy_connection() -> Seq<u8> {
    seq![b'p', b'r', b'o', b'x', b'y', b'-', b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n']
}
/// "te" (RFC 9110 §10.1.4)
pub open spec fn n_te() -> Seq<u8> { seq![b't', b'e'] }
/// "upgrade" (RFC 9110 §7.8)
pub open spec fn n_upgrade() -> Seq<u8> { seq![b'u', b'p', b'g', b'r', b'a', b'd', b'e'] }
/// "proxy-authenticate" (RFC 9110 §11.7.1)
pub open spec fn n_proxy_authenticate() -> Seq<u8> {
    seq![b'p', b'r', b'o', b'x', b'y', b'-', b'a', b'u', b't', b'h', b'e', b'n', b't', b'i', b'c', b'a', b't', b'e']
}
/// "proxy-authorization" (RFC 9110 §11.7.2)
pub open spec fn n_proxy_authorization() -> Seq<u8> {
    seq![b'p', b'r', b'o', b'x', b'y', b'-', b'a', b'u', b't', b'h', b'o', b'r', b'i', b'z', b'a', b't', b'i', b'o', b'n']
}
/// "trailer" (RFC 9110 §6.6.2)
pub open spec fn n_trailer() -> Seq<u8> { seq![b't', b'r', b'a', b'i', b'l', b'e', b'r'] }
/// "expect" (RFC 9110 §10.1.1)
pub open spec fn n_expect() -> Seq<u8> { seq![b'e', b'x', b'p', b'e', b'c', b't'] }
/// The expectation "100-continue" (RFC 9110 §10.1.1)
pub open spec fn v_100_continue() -> Seq<u8> {
    seq![b'1', b'0', b'0', b'-', b'c', b'o', b'n', b't', b'i', b'n', b'u', b'e']
}
/// "max-forwards" (RFC 9110 §7.6.2)
pub open spec fn n_max_forwards() -> Seq<u8> {
    seq![b'm', b'a', b'x', b'-', b'f', b'o', b'r', b'w', b'a', b'r', b'd', b's']
}
/// "via" (RFC 9110 §7.6.3)
pub open spec fn n_via() -> Seq<u8> { seq![b'v', b'i', b'a'] }
/// The connection option "close" (RFC 9112 §9.6)
pub open spec fn n_close() -> Seq<u8> { seq![b'c', b'l', b'o', b's', b'e'] }
/// Methods (RFC 9110 §9.3.6, §9.3.7, §9.3.8)
pub open spec fn m_connect() -> Seq<u8> { seq![b'C', b'O', b'N', b'N', b'E', b'C', b'T'] }
pub open spec fn m_options() -> Seq<u8> { seq![b'O', b'P', b'T', b'I', b'O', b'N', b'S'] }
pub open spec fn m_trace() -> Seq<u8> { seq![b'T', b'R', b'A', b'C', b'E'] }
/// Methods whose content has no defined semantics (RFC 9110 §9.3.1, §9.3.2, §9.3.5)
pub open spec fn m_get() -> Seq<u8> { seq![b'G', b'E', b'T'] }
pub open spec fn m_head() -> Seq<u8> { seq![b'H', b'E', b'A', b'D'] }
pub open spec fn m_delete() -> Seq<u8> { seq![b'D', b'E', b'L', b'E', b'T', b'E'] }

// ------------------------------------------------------------------ bodiless methods (D-066)

/// GET, HEAD or DELETE, compared ignoring ASCII case. RFC 9110 §9.1: "The method token is
/// case-sensitive", so only the upper-case spellings are these methods; "get" is a different
/// method by the RFC. It is included anyway because a lenient back-end may fold the case of
/// the method and then frame it as a bodiless GET (D-066, as D-058 does for CONNECT/TRACE).
pub open spec fn is_bodiless_method(m: Seq<u8>) -> bool {
    eq_ignore_case(m, m_get()) || eq_ignore_case(m, m_head()) || eq_ignore_case(m, m_delete())
}

/// The framing announces no content: no body, or "Content-Length: 0".
/// RFC 9110 §9.3.1 (and the same words for HEAD in §9.3.2 and DELETE in §9.3.5): "Although
/// request message framing is independent of the method used, content received in a GET
/// request has no generally defined semantics, cannot alter the meaning or target of the
/// request, and might lead some implementations to reject the request and close the
/// connection because of its potential as a request smuggling attack (Section 11.2 of
/// [HTTP/1.1]). A client SHOULD NOT generate content in a GET request unless it is made
/// directly to an origin server that has previously indicated, in or out of band, that such a
/// request has a purpose and will be adequately supported."
/// HEAD: the proxy forwards no content (D-066). GET and DELETE: content with Content-Length
/// framing is forwarded since D-104 (user-approved 2026-11-20), chunked is not, and the
/// connection closes after the exchange (`content_on_get_delete`, M4 `exchange_closes`).
pub open spec fn framing_is_empty(f: Framing) -> bool {
    f is NoBody || f == Framing::ContentLength(0)
}

/// GET or DELETE (the exact tokens; case variants are refused, D-095) with content announced by
/// Content-Length (D-104). A back-end that ignores content on these methods (not RFC-compliant,
/// RFC 9112 §6 "Request message framing is independent of method semantics", but deployed;
/// review M-1, A17) reads that content as a further request on the upstream connection. The
/// proxy forwards it, and then never forwards another request on that connection: the exchange
/// closes both connections once its answer is complete (M4 `exchange_closes`), and no further
/// client request is started before that (D-087). So whatever such a back-end makes of the
/// content stays on one connection of one client (TCB.md S-1, S-16), and its answer to it is
/// never delivered (unsolicited upstream octets close the connection, D-089).
pub open spec fn content_on_get_delete(head: RequestHead, bl: BodyLimits) -> bool {
    &&& head.method == m_get() || head.method == m_delete()
    &&& request_framing(head, bl) matches Framing::ContentLength(n) && n > 0
}

/// A case variant of GET, HEAD or DELETE: equal to one of them ignoring ASCII case, but not
/// that exact token (e.g. "head", "Get"). RFC 9110 §9.1: "The method token is case-sensitive
/// because it might be used as a gateway to object-based systems with case-sensitive method
/// names." By the RFC "head" is an unknown method, not HEAD; a lenient recipient may fold it to
/// HEAD. The two readings frame the response differently (RFC 9112 §6.3 rules 1 and 6), so the
/// proxy refuses such a method with 400 (D-095, amends D-079; M4 review F2). Then the
/// case-insensitive comparisons of D-066 and D-079 only ever see the exact upper-case tokens.
pub open spec fn is_bodiless_case_variant(m: Seq<u8>) -> bool {
    is_bodiless_method(m) && m != m_get() && m != m_head() && m != m_delete()
}

// ------------------------------------------------------------------ special names (D-067)

/// The field names the proxy treats specially (lower case): routing (host), the fixed
/// hop-by-hop set of D-054 (connection, keep-alive, proxy-connection, te, transfer-encoding,
/// upgrade, proxy-authenticate, proxy-authorization, trailer), the fields it refuses or
/// checks (expect, max-forwards), the field it generates (via) and the framing fields
/// (content-length, transfer-encoding).
pub open spec fn is_special_name(s: Seq<u8>) -> bool {
    ||| s == n_host()
    ||| s == n_connection()
    ||| s == n_keep_alive()
    ||| s == n_proxy_connection()
    ||| s == n_te()
    ||| s == name_transfer_encoding()
    ||| s == n_upgrade()
    ||| s == n_proxy_authenticate()
    ||| s == n_proxy_authorization()
    ||| s == n_trailer()
    ||| s == n_expect()
    ||| s == n_max_forwards()
    ||| s == n_via()
    ||| s == name_content_length()
}

/// Some field name becomes a special name when "_" is read as "-" (D-039 folding,
/// `eq_folded`), without being that name (up to case): e.g. "Proxy_Authorization",
/// "Keep_Alive", "Max_Forwards". RFC 9110 §5.1 makes such a name a different field; a
/// back-end in the CGI tradition reads it as the special field the proxy did not treat.
/// (Names without "-", such as host or via, have no such look-alike.)
pub open spec fn has_special_lookalike(fields: Seq<Field>) -> bool {
    exists|i: int, s: Seq<u8>|
        0 <= i < fields.len() && is_special_name(s) && #[trigger] eq_folded(fields[i].name, s) && !eq_ignore_case(
            fields[i].name,
            s,
        )
}

// ------------------------------------------------------------------ Expect (D-059, D-105)

/// The Expect field lines are acceptable (D-059 as amended by D-105, user-approved 2026-11-20):
/// there is none, or exactly one, whose value (OWS already removed, D-014) is "100-continue"
/// ignoring ASCII case. RFC 9110 §10.1.1: "Expect = #expectation"; "The Expect field value is
/// case-insensitive."; "The only expectation defined by this specification is "100-continue"
/// (with no defined parameters)."; "A server that receives an Expect field value containing a
/// member other than 100-continue MAY respond with a 417 (Expectation Failed)".
/// Strict where the list syntax leaves room: two Expect lines, a list ("100-continue, x" and
/// also "100-continue, 100-continue" or "100-continue,"), parameters ("100-continue;a=b"), an
/// empty value: all refused (the contract then requires 417, conn_contract.rs (iv)).
pub open spec fn expect_value_ok(fields: Seq<Field>) -> bool {
    let e = field_values(fields, n_expect());
    e.len() == 0 || (e.len() == 1 && eq_ignore_case(e[0], v_100_continue()))
}

/// The head carries an Expect field line.
pub open spec fn has_expect(fields: Seq<Field>) -> bool {
    field_values(fields, n_expect()).len() >= 1
}

// ------------------------------------------------------------------ lists (RFC 9110 §5.6.1)

/// The position of the first "," in `s`, or `s.len()` if there is none.
pub open spec fn comma_pos(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 || s[0] == 0x2C {
        0
    } else {
        1 + comma_pos(s.drop_first())
    }
}

/// `s` cut at every "," (the commas themselves removed). Always at least one item.
pub open spec fn list_items(s: Seq<u8>) -> Seq<Seq<u8>>
    decreases s.len(),
{
    let k = comma_pos(s);
    if k >= s.len() {
        seq![s]
    } else {
        seq![s.subrange(0, k as int)] + list_items(s.subrange(k as int + 1, s.len() as int))
    }
}

/// `s` without leading and trailing SP and HTAB (RFC 9110 §5.6.3, OWS).
pub open spec fn trim_ows(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() >= 1 && is_ows_byte(s[0]) {
        trim_ows(s.drop_first())
    } else if s.len() >= 1 && is_ows_byte(s.last()) {
        trim_ows(s.drop_last())
    } else {
        s
    }
}

/// The elements of a list-valued field line value, OWS removed. RFC 9110 §5.6.1.2: a recipient
/// MUST accept  #element => [ element ] *( OWS "," OWS [ element ] ) ; empty elements are
/// kept here as empty sequences and mean nothing (D-052).
pub open spec fn list_elements(v: Seq<u8>) -> Seq<Seq<u8>> {
    list_items(v).map_values(|x: Seq<u8>| trim_ows(x))
}

// ------------------------------------------------------------------ Connection (RFC 9110 §7.6.1)

/// The elements of all the given list values, one value after the other.
pub open spec fn elements_of(vals: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases vals.len(),
{
    if vals.len() == 0 {
        Seq::<Seq<u8>>::empty()
    } else {
        list_elements(vals[0]) + elements_of(vals.drop_first())
    }
}

/// All connection options of a head, from every Connection field line, in order.
/// RFC 9110 §7.6.1:  Connection = #connection-option ;  connection-option = token
pub open spec fn conn_options(fields: Seq<Field>) -> Seq<Seq<u8>> {
    elements_of(field_values(fields, n_connection()))
}

/// The Connection field lines nominate the field name `name`.
/// RFC 9110 §7.6.1: "Connection options are case-insensitive."
pub open spec fn nominated(fields: Seq<Field>, name: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < conn_options(fields).len() && eq_ignore_case(#[trigger] conn_options(fields)[i], name)
}

/// The request carries the connection option "close" (RFC 9112 §9.6).
pub open spec fn has_close(head: RequestHead) -> bool {
    nominated(head.fields, n_close())
}

/// A connection option the proxy refuses (D-053): one that names, or after "_"-to-"-" folding
/// looks like (D-039), a field the framing or the routing of the forwarded request depends on,
/// or a field the proxy itself generates: Content-Length, Transfer-Encoding, Host, Via.
pub open spec fn refused_option(o: Seq<u8>) -> bool {
    eq_folded(o, name_content_length()) || eq_folded(o, name_transfer_encoding()) || eq_folded(o, n_host())
        || eq_folded(o, n_via())
}

/// Every connection option is empty or a token (RFC 9110 §7.6.1, §5.6.1.2), and none is refused.
pub open spec fn connection_ok(fields: Seq<Field>) -> bool {
    forall|i: int|
        0 <= i < conn_options(fields).len() ==> (conn_options(fields)[i].len() == 0 || is_token(
            conn_options(fields)[i],
        )) && !refused_option(#[trigger] conn_options(fields)[i])
}

// ------------------------------------------------------------------ dropped fields

/// Field names the proxy removes whether nominated or not (D-054). RFC 9110 §7.6.1:
/// "intermediaries SHOULD remove or replace fields that are known to require removal before
/// forwarding, whether or not they appear as a connection-option ... This includes but is not
/// limited to: Proxy-Connection, Keep-Alive, TE, Transfer-Encoding, Upgrade".
/// Also Connection itself ("and then remove the Connection header field itself"),
/// Proxy-Authenticate and Proxy-Authorization (RFC 9110 §11.7.1, §11.7.2: they apply only to the
/// next proxy), and Trailer (D-057: no trailer section is ever forwarded).
pub open spec fn is_hop_by_hop_name(n: Seq<u8>) -> bool {
    ||| eq_ignore_case(n, n_connection())
    ||| eq_ignore_case(n, n_keep_alive())
    ||| eq_ignore_case(n, n_proxy_connection())
    ||| eq_ignore_case(n, n_te())
    ||| eq_ignore_case(n, name_transfer_encoding())
    ||| eq_ignore_case(n, n_upgrade())
    ||| eq_ignore_case(n, n_proxy_authenticate())
    ||| eq_ignore_case(n, n_proxy_authorization())
    ||| eq_ignore_case(n, n_trailer())
}

/// The field is not forwarded: a hop-by-hop name, a name nominated by Connection (RFC 9110
/// §7.6.1: "for each connection-option in this field, remove any header or trailer field(s)
/// from the message with the same name as the connection-option"), or Content-Length (it is
/// replaced by the canonical one, D-055).
pub open spec fn dropped_field(f: Field, all: Seq<Field>) -> bool {
    is_hop_by_hop_name(f.name) || is_cl_field(f) || nominated(all, f.name)
}

/// The fields of `fs` that are not dropped, in order (RFC 9110 §5.3: "a proxy MUST NOT change the
/// order of these field line values when forwarding a message").
pub open spec fn kept_fields(fs: Seq<Field>, all: Seq<Field>) -> Seq<Field>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::<Field>::empty()
    } else if dropped_field(fs[0], all) {
        kept_fields(fs.drop_first(), all)
    } else {
        seq![fs[0]] + kept_fields(fs.drop_first(), all)
    }
}

// ------------------------------------------------------------------ fields the proxy generates

/// Canonical decimal spelling of n: no leading zero ("0" for zero).
pub open spec fn decimal_digits(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 10 {
        seq![(0x30 + n) as u8]
    } else {
        decimal_digits(n / 10) + seq![(0x30 + n % 10) as u8]
    }
}

/// The one framing field of the forwarded head (D-055). RFC 9112 §6.1, §6.2 and §7.1.3
/// ("Content-Length := length; Remove "chunked" from Transfer-Encoding"):
///   NoBody            no field
///   ContentLength(n)  "content-length: <n in canonical decimal>"
///   Chunked           "transfer-encoding: chunked"
pub open spec fn framing_fields(f: Framing) -> Seq<Field> {
    match f {
        Framing::ContentLength(n) => seq![Field { name: name_content_length(), value: decimal_digits(n) }],
        Framing::Chunked => seq![Field { name: name_transfer_encoding(), value: coding_chunked() }],
        _ => Seq::<Field>::empty(),
    }
}

/// Configuration of the proxy, spec view.
pub ghost struct ProxyConfigView {
    /// RFC 9110 §7.6.3:  received-by = pseudonym [ ":" port ] ;  pseudonym = token
    pub pseudonym: Seq<u8>,
    /// Limits on received heads (M1).
    pub head_limits: Limits,
    /// Limits on received bodies (M2).
    pub body_limits: BodyLimits,
}

/// Sensible configuration: the pseudonym is a token and the limits are sensible.
pub open spec fn proxy_config_wf(cfg: ProxyConfigView) -> bool {
    is_token(cfg.pseudonym) && limits_wf(cfg.head_limits) && body_limits_wf(cfg.body_limits)
}

/// "via: 1.1 <pseudonym>". RFC 9110 §7.6.3: "A proxy MUST send an appropriate Via header field
/// ... in each message that it forwards"; Via = #( received-protocol RWS received-by ... );
/// "the protocol-name is omitted when the received protocol is HTTP" (D-056).
pub open spec fn via_field(cfg: ProxyConfigView) -> Field {
    Field { name: n_via(), value: seq![b'1', b'.', b'1', SP] + cfg.pseudonym }
}

// ------------------------------------------------------------------ the transformation

/// The proxy accepts the request head. Each line is a decision entry.
pub open spec fn request_acceptable(head: RequestHead, cfg: ProxyConfigView) -> bool {
    let hosts = field_values(head.fields, n_host());
    let t = head.target;
    // M1 well-formedness (always true for a parsed head).
    &&& valid_request_head(head)
    // M2: a framing every recipient agrees on (D-021 .. D-027, D-039).
    &&& !(request_framing(head, cfg.body_limits) is Invalid)
    // D-058: no CONNECT, no TRACE (any letter case).
    &&& !eq_ignore_case(head.method, m_connect()) && !eq_ignore_case(head.method, m_trace())
    // D-051, RFC 9112 §3.2: exactly one Host field line, with a valid value; else 400.
    &&& hosts.len() == 1 && is_authority(hosts[0])
    // D-049: origin-form, or absolute-form whose authority equals Host up to case (D-051, A16);
    // OPTIONS with an empty absolute-form path is refused (D-058).
    &&& is_origin_form(t) || (is_absolute_form(t) && eq_ignore_case(abs_authority(t), hosts[0]) && !(
    eq_ignore_case(head.method, m_options()) && !(abs_path_query(t).len() >= 1 && abs_path_query(t)[0]
        == 0x2F)))
    // D-052, D-053: Connection is a valid list and nominates nothing refused.
    &&& connection_ok(head.fields)
    // D-059, D-105: no Expect field, or exactly "Expect: 100-continue" (forwarded unchanged);
    // RFC 9110 §10.1.1 "A client MUST NOT generate a 100-continue expectation in a request that
    // does not include content": with Expect the framing must announce content.
    &&& expect_value_ok(head.fields)
    &&& has_expect(head.fields) ==> !framing_is_empty(request_framing(head, cfg.body_limits))
    // D-058: no OPTIONS with Max-Forwards.
    &&& !(eq_ignore_case(head.method, m_options()) && field_values(head.fields, n_max_forwards()).len() > 0)
    // D-066 as amended by D-104, RFC 9110 §9.3.1, §9.3.2, §9.3.5: no content on HEAD; GET and
    // DELETE may carry Content-Length content (the exchange then closes, `content_on_get_delete`),
    // never chunked content (any letter case of the three, though case variants are refused).
    &&& eq_ignore_case(head.method, m_head()) ==> framing_is_empty(request_framing(head, cfg.body_limits))
    &&& is_bodiless_method(head.method) ==> !(request_framing(head, cfg.body_limits) is Chunked)
    // D-095, RFC 9110 §9.1 ("The method token is case-sensitive"): no case variant of GET,
    // HEAD or DELETE that is not the exact token (M4 review F2).
    &&& !is_bodiless_case_variant(head.method)
    // D-067: no "_" look-alike of a name the proxy treats specially.
    &&& !has_special_lookalike(head.fields)
}

/// The head the proxy forwards for `head`, or None if it rejects the request.
pub open spec fn transform_request_head(head: RequestHead, cfg: ProxyConfigView) -> Option<RequestHead> {
    if request_acceptable(head, cfg) {
        Some(
            RequestHead {
                method: head.method,
                target: origin_target(head.target),
                fields: kept_fields(head.fields, head.fields) + framing_fields(
                    request_framing(head, cfg.body_limits),
                ) + seq![via_field(cfg)],
            },
        )
    } else {
        None
    }
}

/// The request the proxy forwards for `r`: the transformed head, the same content, and no
/// trailer fields (D-057). None if the proxy rejects it.
pub open spec fn proxy_request(r: Request, cfg: ProxyConfigView) -> Option<Request> {
    match transform_request_head(r.head, cfg) {
        Some(h) => Some(Request { head: h, body: r.body, trailers: Seq::<Field>::empty() }),
        None => None,
    }
}

} // verus!
