//! Lemmas about `field_values` and the framing decision.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::framing::*;

verus! {

/// Field line `f` is named `name` (ASCII case-insensitively).
pub open spec fn named(f: Field, name: Seq<u8>) -> bool {
    eq_ignore_case(f.name, name)
}

/// No field line is named `name`.
pub open spec fn none_named(fields: Seq<Field>, name: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < fields.len() ==> !named(#[trigger] fields[j], name)
}

/// Field line `i` is the only one named `name`.
pub open spec fn only_named_at(fields: Seq<Field>, name: Seq<u8>, i: int) -> bool {
    &&& 0 <= i < fields.len()
    &&& named(fields[i], name)
    &&& forall|j: int| 0 <= j < fields.len() && j != i ==> !named(#[trigger] fields[j], name)
}

/// `field_values` is empty exactly when no field line has the name.
pub proof fn lemma_fv_none(fields: Seq<Field>, name: Seq<u8>)
    ensures
        field_values(fields, name).len() == 0 <==> none_named(fields, name),
    decreases fields.len(),
{
    if fields.len() > 0 {
        let rest = fields.drop_first();
        lemma_fv_none(rest, name);
        if eq_ignore_case(fields[0].name, name) {
            assert(named(fields[0], name));
        } else {
            if none_named(rest, name) {
                assert forall|j: int| 0 <= j < fields.len() implies !named(#[trigger] fields[j], name) by {
                    if j > 0 {
                        assert(fields[j] == rest[j - 1]);
                    }
                }
            }
            if none_named(fields, name) {
                assert forall|j: int| 0 <= j < rest.len() implies !named(#[trigger] rest[j], name) by {
                    assert(rest[j] == fields[j + 1]);
                }
            }
        }
    }
}

/// One entry: exactly one field line has the name, and the entry is its value.
pub proof fn lemma_fv_one(fields: Seq<Field>, name: Seq<u8>) -> (i: int)
    requires
        field_values(fields, name).len() == 1,
    ensures
        only_named_at(fields, name, i),
        field_values(fields, name)[0] == fields[i].value,
    decreases fields.len(),
{
    let rest = fields.drop_first();
    if eq_ignore_case(fields[0].name, name) {
        lemma_fv_none(rest, name);
        assert(field_values(rest, name).len() == 0);
        assert forall|j: int| 0 <= j < fields.len() && j != 0 implies !named(#[trigger] fields[j], name) by {
            assert(fields[j] == rest[j - 1]);
        }
        0
    } else {
        let i0 = lemma_fv_one(rest, name);
        assert(rest[i0] == fields[i0 + 1]);
        assert forall|j: int| 0 <= j < fields.len() && j != i0 + 1 implies !named(#[trigger] fields[j], name) by {
            if j > 0 {
                assert(fields[j] == rest[j - 1]);
            }
        }
        i0 + 1
    }
}

/// Conversely: if exactly field line `i` has the name, there is one entry, its value.
pub proof fn lemma_fv_single(fields: Seq<Field>, name: Seq<u8>, i: int)
    requires
        only_named_at(fields, name, i),
    ensures
        field_values(fields, name).len() == 1,
        field_values(fields, name)[0] == fields[i].value,
    decreases fields.len(),
{
    let rest = fields.drop_first();
    if i == 0 {
        assert forall|j: int| 0 <= j < rest.len() implies !named(#[trigger] rest[j], name) by {
            assert(rest[j] == fields[j + 1]);
        }
        lemma_fv_none(rest, name);
    } else {
        assert(!named(fields[0], name));
        assert(rest[i - 1] == fields[i]);
        assert forall|j: int| 0 <= j < rest.len() && j != i - 1 implies !named(#[trigger] rest[j], name) by {
            assert(rest[j] == fields[j + 1]);
        }
        lemma_fv_single(rest, name, i - 1);
    }
}

/// A field line with the name gives at least one entry.
pub proof fn lemma_fv_some(fields: Seq<Field>, name: Seq<u8>, i: int)
    requires
        0 <= i < fields.len(),
        named(fields[i], name),
    ensures
        field_values(fields, name).len() >= 1,
{
    lemma_fv_none(fields, name);
}

/// Two field lines with the name give at least two entries.
pub proof fn lemma_fv_two(fields: Seq<Field>, name: Seq<u8>, i: int, j: int)
    requires
        0 <= i < j < fields.len(),
        named(fields[i], name),
        named(fields[j], name),
    ensures
        field_values(fields, name).len() >= 2,
    decreases fields.len(),
{
    let rest = fields.drop_first();
    assert(rest[j - 1] == fields[j]);
    if i == 0 {
        lemma_fv_some(rest, name, j - 1);
    } else {
        assert(rest[i - 1] == fields[i]);
        lemma_fv_two(rest, name, i - 1, j - 1);
    }
}

/// If there is exactly one entry and field line `i` has the name, the entry is its value.
pub proof fn lemma_fv_one_is(fields: Seq<Field>, name: Seq<u8>, i: int)
    requires
        0 <= i < fields.len(),
        named(fields[i], name),
        field_values(fields, name).len() == 1,
    ensures
        field_values(fields, name)[0] == fields[i].value,
{
    let i0 = lemma_fv_one(fields, name);
    if i0 != i {
        assert(!named(fields[i], name));
    }
}

/// Appending one field line.
pub proof fn lemma_fv_push(fs: Seq<Field>, f: Field, name: Seq<u8>)
    ensures
        field_values(fs.push(f), name) == if named(f, name) {
            field_values(fs, name).push(f.value)
        } else {
            field_values(fs, name)
        },
    decreases fs.len(),
{
    let fs2 = fs.push(f);
    if fs.len() == 0 {
        assert(fs2[0] == f);
        assert(fs2.drop_first() =~= Seq::<Field>::empty());
        assert(field_values(fs2.drop_first(), name) =~= Seq::<Seq<u8>>::empty());
        assert(field_values(fs, name) =~= Seq::<Seq<u8>>::empty());
        if named(f, name) {
            assert(field_values(fs2, name) =~= field_values(fs, name).push(f.value));
        }
    } else {
        lemma_fv_push(fs.drop_first(), f, name);
        assert(fs2[0] == fs[0]);
        assert(fs2.drop_first() =~= fs.drop_first().push(f));
        if named(f, name) {
            assert(field_values(fs2, name) =~= field_values(fs, name).push(f.value));
        }
    }
}

/// The two framing names have different lengths, so no field line is both.
pub proof fn lemma_te_cl_disjoint(f: Field)
    ensures
        !(is_te_field(f) && is_cl_field(f)),
{
    assert(name_transfer_encoding().len() == 17);
    assert(name_content_length().len() == 14);
}

} // verus!
