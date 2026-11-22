//! Lemmas about the frozen M1 spec (proof code only; nothing here is trusted).
//!
//!   lines.rs    -- one line: request-line and field-line facts, uniqueness, construction
//!   head.rs     -- line structure of a whole head: CR/LF shape, CRLF CRLF only at the end,
//!                  splitting at the first CR, uniqueness, serializer lemmas
//!   contract.rs -- lemmas about `accepts` / `has_accepted_prefix` used by the exec parser
//!                  and by the contract theorems

pub mod lines;
pub mod head;
pub mod contract;
pub mod numbers;
pub mod framing;
pub mod chunked;
pub mod decoder;
pub mod m3_numbers;
pub mod m3_transform;
pub mod m3_stream;
pub mod m3_output;
pub mod m3_limits;
pub mod m3_lenient_lines;
pub mod m3_lenient;
pub mod m3_lenient_out;
pub mod m3_prefix;
pub mod m3_exec_lists;
pub mod m3_exec_machine;
pub mod m3_boundary;
pub mod m4_head;
pub mod m4_transform;
pub mod m4_error;
pub mod m4_answer;
pub mod m4_output;
pub mod m4_incomplete;
pub mod m4_exec_head;
pub mod m4_exec_hope;
pub mod m4_exec_conn;
