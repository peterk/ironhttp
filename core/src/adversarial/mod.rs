//! Adversarial review of the M1 spec: proof obligations only (no exec code).
//! Depends on core/src/spec only; none of the statements in spec/theorems.rs is used as a fact.

pub mod m1_structure;
pub mod m1_attacks;
pub mod m1_sample_tools;
pub mod m1_samples;
pub mod m1_audit;
pub mod m1_limit_samples;
pub mod m1_unique;
pub mod m2_framing;
pub mod m2_chunked;
pub mod m2_request;
pub mod m2_decoder;
pub mod m2_samples;
pub mod m3_chain;
pub mod m3_recipient;
pub mod m3_transform;
pub mod m4_error_pairing;
pub mod m4_head_case;
pub mod m4_eof_order;
pub mod m4_degenerate;
pub mod m4_vacuity;
