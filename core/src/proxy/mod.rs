//! M3 exec code: the head transformation and the request-side proxy state machine.
//!
//!   helpers.rs   -- exec helpers (literals, name/list/target checks), each equal to a spec fn
//!   transform.rs -- `ProxyTransform`: implements the frozen trait `HeadTransform`
//!   machine.rs   -- `Proxy`: implements the frozen trait `RequestProxy`
//! See docs/M3_EXEC_NOTES.md.

pub mod helpers;
pub mod transform;
pub mod machine;
