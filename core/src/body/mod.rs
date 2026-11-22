//! Exec code for request bodies (M2).
//!
//!   decoder.rs   -- `Decoder`: the streaming body decoder, implementing the frozen trait
//!                   `spec::body_contract::BodyDecoder`
//!   serialize.rs -- canonical chunk serializer pieces

pub mod decoder;
pub mod serialize;
