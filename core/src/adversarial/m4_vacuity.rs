//! Adversarial review of M4, finding F5: `thm_pairing` and `thm_error_paired` are vacuous for
//! some well-formed configurations, because their premise `client_limits_ok` cannot be met
//! with usize limits when the response-head limit is near usize::MAX.
//! Before the amendment, `witness_pairing_vacuous_config` exhibited a configuration with
//! `conn_config_wf` for which no client limits satisfy `client_limits_ok`. After the amendment
//! (D-097: `conn_config_wf` bounds the forwarded growth to fit a usize) it is CLOSED:
//! - `closed_pairing_vacuous_config`: that configuration is no longer `conn_config_wf` (and
//!   still admits no client limits);
//! - `closed_pairing_never_vacuous`: every well-formed configuration admits client limits
//!   (`thm_client_limits_exist`, proved in theorems_m4.rs).
//! Proof obligations only.

use vstd::prelude::*;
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
use crate::spec::sanity_m4::*;

verus! {

/// The example configuration with the largest response-head length limit.
pub open spec fn cfg_big() -> ConnConfigView {
    ConnConfigView {
        proxy: pc(),
        resp_head_limits: Limits { max_head_len: usize::MAX, max_fields: 20, max_line_len: 200 },
        resp_body_limits: crate::spec::sanity_m2::lim(),
        max_interim: 2,
    }
}

/// CLOSURE (F5, formerly `witness_pairing_vacuous_config`). The configuration still admits no
/// client limits, but it is no longer well-formed, so the pairing theorems need not cover it.
pub proof fn closed_pairing_vacuous_config()
    ensures
        !conn_config_wf(cfg_big()),
        forall|ohl: Limits, obl: BodyLimits| !#[trigger] client_limits_ok(cfg_big(), ohl, obl),
{
    assert forall|ohl: Limits, obl: BodyLimits| !#[trigger] client_limits_ok(cfg_big(), ohl, obl) by {
        assert(ohl.max_head_len <= usize::MAX);
    }
}

/// CLOSURE (F5), in general: for every well-formed configuration the premise
/// `client_limits_ok` of `thm_pairing` and `thm_error_paired` can be met.
pub proof fn closed_pairing_never_vacuous()
    ensures
        forall|cfg: ConnConfigView|
            #[trigger] conn_config_wf(cfg) ==> exists|ohl: Limits, obl: BodyLimits| client_limits_ok(cfg, ohl, obl),
{
    crate::theorems_m4::prove_thm_client_limits_exist();
    assert(crate::spec::theorems_m4::thm_client_limits_exist());
}

} // verus!
