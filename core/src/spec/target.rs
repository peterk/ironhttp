//! The request-target of a request the proxy forwards, and the authority in it and in Host.
//! Refines the lexical M1 target (D-009). Sources: RFC 9112 §3.2, §3.2.1, §3.2.2;
//! RFC 9110 §4.1, §4.2.1, §7.2; RFC 3986 §2.1-§2.3, §3.2, §3.3, §3.4.
//!
//! Only two of the four forms of RFC 9112 §3.2 are accepted (D-049):
//!   origin-form    "/" path [ "?" query ]
//!   absolute-form  restricted to  "http://" authority path-abempty [ "?" query ]
//! with a deliberately small authority grammar (D-050). The proxy always emits origin-form.
//! The path and query octets are every VCHAR except "#" (D-103, amends D-049): wider than
//! RFC 3986, for compatibility with common clients.

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::chunked::*;

verus! {

/// RFC 3986 §2.3:  unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"
pub open spec fn is_unreserved(b: u8) -> bool {
    is_alpha(b) || is_digit(b) || b == 0x2D || b == 0x2E || b == 0x5F || b == 0x7E
}

/// RFC 3986 §2.2:  sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="
pub open spec fn is_sub_delim(b: u8) -> bool {
    b == 0x21 || b == 0x24 || b == 0x26 || b == 0x27 || b == 0x28 || b == 0x29 || b == 0x2A || b == 0x2B
        || b == 0x2C || b == 0x3B || b == 0x3D
}

/// One octet of a path or query as accepted by the proxy (D-049, amended by D-103, user-approved
/// 2026-11-20): every VCHAR (%x21-7E, RFC 5234 B.1) except "#" (%x23); "%" only as the first
/// octet of a pct-encoded triplet (checked by `pct_encoded_at`).
/// RFC 3986 §3.3, §3.4 allow only  pchar = unreserved / pct-encoded / sub-delims / ":" / "@"
/// and query = *( pchar / "/" / "?" ); the proxy also accepts  "[" "]" "{" "}" "|" "^" "`" DQUOTE
/// "<" ">" "\"  (%x5B %x5D %x7B %x7D %x7C %x5E %x60 %x22 %x3C %x3E %x5C), which RFC 3986 does
/// not allow unencoded but common clients (curl, browsers' "a[]=1" query forms, JSON in
/// queries) send. Not included: SP, CTLs, DEL, "#" (it would start a fragment, RFC 3986 §3.5,
/// which a request-target never has, RFC 9112 §3.2), obs-text (%x80-FF), a bare "%".
/// None of these octets can end the request-line or the target (M1 splits at SP and CRLF
/// only, D-009), so framing is unaffected; a back-end that normalises "\" to "/" or decodes
/// such octets may see a different path than an ACL in front of it (deployment note, D-103).
pub open spec fn is_path_query_octet(b: u8) -> bool {
    is_vchar(b) && b != 0x23
}

/// RFC 3986 §2.1:  pct-encoded = "%" HEXDIG HEXDIG   -- starting at position `i` of `s`.
pub open spec fn pct_encoded_at(s: Seq<u8>, i: int) -> bool {
    i + 2 < s.len() && is_hexdig(s[i + 1]) && is_hexdig(s[i + 2])
}

/// `s` is a run of path and query octets in which every "%" starts a pct-encoded triplet.
pub open spec fn is_path_query(s: Seq<u8>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> is_path_query_octet(#[trigger] s[i])
    &&& forall|i: int| 0 <= i < s.len() && s[i] == 0x25 ==> #[trigger] pct_encoded_at(s, i)
}

/// RFC 9112 §3.2.1:  origin-form   = absolute-path [ "?" query ]
/// RFC 9110 §4.1:    absolute-path = 1*( "/" segment );  RFC 3986 §3.3: segment = *pchar
/// Written as: the first octet is "/", and all octets are path and query octets (the first "?"
/// ends the path). No fragment: "#" is not a path or query octet. Since D-103 the octet set is
/// wider than RFC 3986 pchar (see `is_path_query_octet`).
pub open spec fn is_origin_form(t: Seq<u8>) -> bool {
    t.len() >= 1 && t[0] == 0x2F && is_path_query(t)
}

/// "http://"  (RFC 9110 §4.2.1:  http-URI = "http" "://" authority path-abempty [ "?" query ])
pub open spec fn http_prefix() -> Seq<u8> {
    seq![b'h', b't', b't', b'p', b':', b'/', b'/']
}

/// The number of octets of `u` before the first "/", "?" or "#" (all of `u` if there is none).
/// RFC 3986 §3.2: "The authority component is preceded by a double slash ("//") and is
/// terminated by the next slash ("/"), question mark ("?"), or number sign ("#") character, or
/// by the end of the URI."
pub open spec fn authority_len(u: Seq<u8>) -> nat
    decreases u.len(),
{
    if u.len() == 0 || u[0] == 0x2F || u[0] == 0x3F || u[0] == 0x23 {
        0
    } else {
        1 + authority_len(u.drop_first())
    }
}

/// The octets of an absolute-form target after "http://".
pub open spec fn after_scheme(t: Seq<u8>) -> Seq<u8> {
    t.subrange(7, t.len() as int)
}

/// The authority of an absolute-form target.
pub open spec fn abs_authority(t: Seq<u8>) -> Seq<u8> {
    after_scheme(t).subrange(0, authority_len(after_scheme(t)) as int)
}

/// The path-abempty [ "?" query ] of an absolute-form target: everything after the authority.
pub open spec fn abs_path_query(t: Seq<u8>) -> Seq<u8> {
    after_scheme(t).subrange(authority_len(after_scheme(t)) as int, after_scheme(t).len() as int)
}

/// The authority accepted in an absolute-form target and in a Host field value (D-050):
///   host [ ":" port ]   with   host = 1*( ALPHA / DIGIT / "-" / "." ),   port = 1*DIGIT
/// A strict subset of RFC 3986 §3.2 (authority = [ userinfo "@" ] host [ ":" port ]) and of
/// RFC 9110 §7.2 (Host = uri-host [ ":" port ]): no userinfo, no IP-literal, no pct-encoded or
/// sub-delims in a reg-name, no empty host (RFC 9110 §4.2.1: "A sender MUST NOT generate an
/// "http" URI with an empty host identifier"), no empty port.
/// Written directly: octets are ALPHA, DIGIT, "-", ".", ":"; the first is not ":"; the last is
/// not ":"; every octet after a ":" is a DIGIT (so there is at most one ":").
pub open spec fn is_authority(a: Seq<u8>) -> bool {
    &&& a.len() >= 1
    &&& forall|i: int|
        0 <= i < a.len() ==> is_alpha(#[trigger] a[i]) || is_digit(a[i]) || a[i] == 0x2D || a[i] == 0x2E
            || a[i] == 0x3A
    &&& a[0] != 0x3A
    &&& a[a.len() - 1] != 0x3A
    &&& forall|i: int, j: int| 0 <= i < j < a.len() && (#[trigger] a[i]) == 0x3A ==> is_digit(#[trigger] a[j])
}

/// The accepted absolute-form (D-049): RFC 9112 §3.2.2  absolute-form = absolute-URI,
/// restricted to RFC 9110 §4.2.1  "http" "://" authority path-abempty [ "?" query ]
/// with the scheme in lower case, the authority of `is_authority`, and RFC 3986 §3.3
/// path-abempty = *( "/" segment ). After the authority comes nothing, or "/" or "?" and then
/// path and query octets.
pub open spec fn is_absolute_form(t: Seq<u8>) -> bool {
    &&& t.len() >= 7
    &&& t.subrange(0, 7) == http_prefix()
    &&& is_authority(abs_authority(t))
    &&& is_path_query(abs_path_query(t))
}

/// The origin-form the proxy emits for an accepted target.
/// origin-form: unchanged. absolute-form: its path and query; RFC 9112 §3.2.1: "If the target
/// URI's path component is empty, the client MUST send "/" as the path within the origin-form
/// of request-target." RFC 9110 §7.7: "A proxy MUST NOT modify the "absolute-path" and "query"
/// parts of the received target URI ... except as required by that forwarding protocol."
pub open spec fn origin_target(t: Seq<u8>) -> Seq<u8> {
    if is_origin_form(t) {
        t
    } else if abs_path_query(t).len() >= 1 && abs_path_query(t)[0] == 0x2F {
        abs_path_query(t)
    } else {
        seq![0x2Fu8] + abs_path_query(t)
    }
}

} // verus!
