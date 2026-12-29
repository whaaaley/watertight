//! What the proof in text.rs has to say, written apart from it. `scripts/check model` adds this file to it.
use crate::spec::*;
use vstd::prelude::*;

verus! {

fn u32_says(memory: &[u8], pos: u32, end: u32) -> (found: (u32, u32))
    requires
        end <= memory@.len(),
    ensures
        found.1 != 0 ==> pos < found.1 <= end && is_number(32, memory@.take(end as int).subrange(pos as int, found.1 as int), found.0 as nat),
        found.1 == 0 ==> found.0 == 0 && !exists|stop: int, value: nat| pos <= stop <= end
            && #[trigger] is_number(32, memory@.take(end as int).subrange(pos as int, stop), value),
{
    crate::text::u32(memory, pos, end)
}

fn sealed_says(memory: &[u8], len: u32) -> (found: u32)
    requires
        len <= memory@.len(),
    ensures
        found == 0 <==> !exists|ids: Seq<u8>| #[trigger] framed(memory@.take(len as int), ids),
        found == 1 <==> exists|ids: Seq<u8>| #[trigger] framed(memory@.take(len as int), ids) && ids.contains(2),
        found == 2 <==> exists|ids: Seq<u8>| #[trigger] framed(memory@.take(len as int), ids) && !ids.contains(2),
{
    crate::text::sealed(memory, len)
}

} // verus!
