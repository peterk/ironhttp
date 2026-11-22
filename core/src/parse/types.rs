//! Exec result types of the head parser. All of them are plain offsets into the buffer the
//! parser was called on (zero-copy); their meaning is given by `view(buf)`.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::limits::*;
#[allow(unused_imports)]
use crate::spec::contract::*;

verus! {

/// The half-open octet range `start..end` of a buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    /// The span lies inside a buffer of `len` octets.
    pub open spec fn wf(&self, len: nat) -> bool {
        self.start <= self.end <= len
    }

    /// The octets the span denotes in `buf`.
    pub open spec fn view(&self, buf: Seq<u8>) -> Seq<u8> {
        buf.subrange(self.start as int, self.end as int)
    }
}

/// One field line: where its name and its value (without surrounding OWS) are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldSpans {
    pub name: Span,
    pub value: Span,
}

impl FieldSpans {
    pub open spec fn wf(&self, len: nat) -> bool {
        self.name.wf(len) && self.value.wf(len)
    }

    pub open spec fn view(&self, buf: Seq<u8>) -> Field {
        Field { name: self.name.view(buf), value: self.value.view(buf) }
    }
}

/// The abstract fields denoted by a sequence of field spans.
pub open spec fn fields_view(spans: Seq<FieldSpans>, buf: Seq<u8>) -> Seq<Field> {
    Seq::new(spans.len(), |i: int| spans[i].view(buf))
}

/// A parsed request head: method, request-target and the field lines in order.
#[derive(Debug)]
pub struct HeadSpans {
    pub method: Span,
    pub target: Span,
    pub fields: Vec<FieldSpans>,
}

impl HeadSpans {
    /// Every span lies inside a buffer of `len` octets.
    pub open spec fn wf(&self, len: nat) -> bool {
        &&& self.method.wf(len)
        &&& self.target.wf(len)
        &&& forall|i: int| 0 <= i < self.fields@.len() ==> (#[trigger] self.fields@[i]).wf(len)
    }

    /// The abstract request head the spans denote in `buf`.
    pub open spec fn view(&self, buf: Seq<u8>) -> RequestHead {
        RequestHead {
            method: self.method.view(buf),
            target: self.target.view(buf),
            fields: fields_view(self.fields@, buf),
        }
    }
}

/// Result of one call of the streaming head parser.
#[derive(Debug)]
pub enum ParseResult {
    /// The first `consumed` octets of the buffer are a request head; `head` points into them.
    Complete { head: HeadSpans, consumed: usize },
    /// No head yet; call again with more octets.
    Incomplete,
    /// No head, whatever follows.
    Reject,
}

impl ParseResult {
    /// The spec-level outcome this result denotes for the buffer contents `buf`.
    pub open spec fn view(&self, buf: Seq<u8>) -> ParseOutcome {
        match *self {
            ParseResult::Complete { head, consumed } => ParseOutcome::Complete {
                head: head.view(buf),
                consumed: consumed as nat,
            },
            ParseResult::Incomplete => ParseOutcome::Incomplete,
            ParseResult::Reject => ParseOutcome::Reject,
        }
    }

    /// Well-formedness of a result for a buffer of `len` octets: every span lies inside the
    /// consumed prefix, and the number of fields (the only allocation) respects the limit.
    pub open spec fn wf(&self, len: nat, limits: Limits) -> bool {
        match *self {
            ParseResult::Complete { head, consumed } => {
                &&& consumed <= len
                &&& consumed <= limits.max_head_len
                &&& head.wf(consumed as nat)
                &&& head.fields@.len() <= limits.max_fields
            },
            _ => true,
        }
    }
}

/// The view of spans that lie inside a prefix of `buf` is the same in the prefix and in `buf`.
pub proof fn lemma_view_prefix(hs: HeadSpans, buf: Seq<u8>, end: int)
    requires
        0 <= end <= buf.len(),
        hs.wf(end as nat),
    ensures
        hs.view(buf.subrange(0, end)) == hs.view(buf),
{
    let h = buf.subrange(0, end);
    assert(hs.method.view(h) =~= hs.method.view(buf));
    assert(hs.target.view(h) =~= hs.target.view(buf));
    assert forall|i: int| 0 <= i < hs.fields@.len() implies fields_view(hs.fields@, h)[i] == fields_view(
        hs.fields@,
        buf,
    )[i] by {
        let f = hs.fields@[i];
        assert(f.wf(end as nat));
        assert(f.name.view(h) =~= f.name.view(buf));
        assert(f.value.view(h) =~= f.value.view(buf));
    }
    assert(fields_view(hs.fields@, h) =~= fields_view(hs.fields@, buf));
}

} // verus!
