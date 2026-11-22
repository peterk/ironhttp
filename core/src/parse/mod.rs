//! The exec streaming parser for a request head (M1).
//!
//!   types.rs -- zero-copy result types (spans into the caller's buffer) and their spec views
//!   line.rs  -- exec parsers for one request-line and one field-line
//!   head.rs  -- `parse_request_head`: the streaming entry point, verified against
//!               `spec::contract::parse_request_head_contract`

pub mod types;
pub mod line;
pub mod head;
