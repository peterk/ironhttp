//! M5: an exec checker for the start-up validation of the configuration (TCB.md S-8).
//!
//! The shell calls `conn_config_ok` once at start-up and refuses to start when it is false, so
//! that the precondition `conn_config_wf` of `ConnectionCore::new` (erased in a plain build)
//! holds for every connection. Each function ensures equality with its spec predicate.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::limits::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::spec::conn_contract::*;
use crate::parse::line::is_tchar_exec;

verus! {

/// RFC 9110 §5.6.2 token (`is_token`) on a whole byte slice.
pub fn is_token_exec(s: &[u8]) -> (r: bool)
    ensures
        r == is_token(s@),
{
    if s.len() == 0 {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|k: int| 0 <= k < i ==> is_tchar(#[trigger] s@[k]),
        decreases s@.len() - i,
    {
        if !is_tchar_exec(s[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `limits_wf` (request-head limits).
pub fn limits_ok(l: &Limits) -> (r: bool)
    ensures
        r == limits_wf(*l),
{
    12 <= l.max_line_len && l.max_line_len <= usize::MAX - 4 && l.max_line_len + 4 <= l.max_head_len
}

/// `resp_limits_wf` (response-head limits).
pub fn resp_limits_ok(l: &Limits) -> (r: bool)
    ensures
        r == resp_limits_wf(*l),
{
    13 <= l.max_line_len && l.max_line_len <= usize::MAX - 4 && l.max_line_len + 4 <= l.max_head_len
}

/// `body_limits_wf`.
pub fn body_limits_ok(l: &BodyLimits) -> (r: bool)
    ensures
        r == body_limits_wf(*l),
{
    2 <= l.max_trailer_len
}

/// `proxy_config_wf`.
pub fn proxy_config_ok(cfg: &ProxyConfig) -> (r: bool)
    ensures
        r == proxy_config_wf(cfg.view()),
{
    is_token_exec(cfg.via_pseudonym.as_slice()) && limits_ok(&cfg.head_limits) && body_limits_ok(&cfg.body_limits)
}

/// `conn_config_wf`: the precondition of `ConnectionCore::new`.
pub fn conn_config_ok(cfg: &ConnConfig) -> (r: bool)
    ensures
        r == conn_config_wf(cfg.view()),
{
    let inl = &cfg.resp_head_limits;
    let p = cfg.proxy.via_pseudonym.len();
    // inl.max_head_len + inl.max_fields + 68 + p <= usize::MAX, without overflow.
    let sum_ok = inl.max_head_len <= usize::MAX - inl.max_fields
        && inl.max_head_len + inl.max_fields <= usize::MAX - 68
        && inl.max_head_len + inl.max_fields + 68 <= usize::MAX - p;
    proxy_config_ok(&cfg.proxy) && resp_limits_ok(&cfg.resp_head_limits) && body_limits_ok(&cfg.resp_body_limits)
        && sum_ok && inl.max_line_len < usize::MAX && inl.max_fields <= usize::MAX - 3
}

} // verus!
