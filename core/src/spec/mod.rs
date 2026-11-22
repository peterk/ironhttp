//! M1 specification: request-line and field lines of an HTTP/1.1 request head.
//! M2 specification: message framing of a request (body length, chunked coding).
//!
//! Spec code only (spec fns, ghost types, theorem statements, contracts).
//! Human-readable walkthrough: docs/M1_SPEC_NOTES.md. Strictness choices: SPEC_DECISIONS.md.
//!
//!   chars.rs     -- octet classes and lexical elements (token, OWS, field-value, ...)
//!   message.rs   -- the abstract request head and its well-formedness
//!   grammar.rs   -- the wire grammar (a relation) and the canonical serializer
//!   limits.rs    -- size limits
//!   contract.rs  -- what the streaming exec parser must guarantee
//!   theorems.rs  -- theorem statements (proved elsewhere, by the prover)
//!   sanity.rs    -- verified concrete examples (non-vacuity evidence; not part of the spec)
//!
//! M2 (walkthrough: docs/M2_SPEC_NOTES.md), in reading order:
//!   body_limits.rs   -- size limits on a body
//!   framing.rs       -- the framing decision: no body / Content-Length / chunked / invalid
//!   chunked.rs       -- the chunked wire grammar (a relation) and the canonical chunk serializer
//!   request.rs       -- a whole request on the wire: head followed by body
//!   body_contract.rs -- exec types and what the exec framing function and decoder must guarantee
//!   theorems_m2.rs   -- theorem statements (proved elsewhere, by the prover)
//!   sanity_m2.rs     -- verified concrete examples (not part of the spec)
//!
//! M3 (walkthrough: docs/M3_SPEC_NOTES.md), in reading order:
//!   target.rs         -- accepted request-target forms, the authority, the emitted origin-form
//!   transform.rs      -- what the proxy forwards for one request (or None: rejected)
//!   stream.rs         -- streams of requests and the octets the proxy writes for them
//!   recipient.rs      -- a deliberately liberal model of a downstream recipient (for T4)
//!   proxy_contract.rs -- exec types and what the exec head transform and proxy must guarantee
//!   theorems_m3.rs    -- theorem statements, incl. the no-smuggling theorem T1..T5
//!   sanity_m3.rs      -- verified concrete examples (not part of the spec)
//!
//! M4 (walkthrough: docs/M4_SPEC_NOTES.md), in reading order:
//!   response.rs           -- the status line, the abstract response head, its grammar and serializer
//!   response_framing.rs   -- response body length (RFC 9112 §6.3), the answer to one request
//!   response_transform.rs -- what the proxy forwards for a response; its own error responses
//!   connection.rs         -- the connection model: four histories, pairing, the invariant
//!   conn_contract.rs      -- exec types and what the exec response parser and connection must guarantee
//!   theorems_m4.rs        -- theorem statements, incl. the pairing theorems P-1 .. P-4
//!   sanity_m4.rs          -- verified concrete examples (not part of the spec)

pub mod chars;
pub mod message;
pub mod grammar;
pub mod limits;
pub mod contract;
pub mod theorems;
pub mod sanity;
pub mod body_limits;
pub mod framing;
pub mod chunked;
pub mod request;
pub mod body_contract;
pub mod theorems_m2;
pub mod sanity_m2;
pub mod target;
pub mod transform;
pub mod stream;
pub mod recipient;
pub mod proxy_contract;
pub mod theorems_m3;
pub mod sanity_m3;
pub mod response;
pub mod response_framing;
pub mod response_transform;
pub mod connection;
pub mod conn_contract;
pub mod theorems_m4;
pub mod sanity_m4;
