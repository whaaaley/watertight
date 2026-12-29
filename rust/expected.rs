//! What the proofs of the Rust version have to say, written apart from them, as proofs/Expected is for Lean.
//! `scripts/check verus` adds this file to the program, and Verus must derive each statement from the program's own.
use super::*;

verus! {

fn number_says(bytes: &[u8], start: usize) -> (found: Option<(u32, usize)>)
    ensures
        found matches Some((value, end)) ==> start < end <= bytes@.len()
            && is_number(32, bytes@.subrange(start as int, end as int), value as nat),
        found is None ==> !exists|end: int, value: nat| start <= end <= bytes@.len()
            && #[trigger] is_number(32, bytes@.subrange(start as int, end), value),
{
    number(bytes, start)
}

fn verdict_says(bytes: &[u8]) -> (found: Verdict)
    ensures
        found == Verdict::NotAModule <==> !exists|ids: Seq<u8>| #[trigger] framed(bytes@, ids),
        found == Verdict::HasImportSection <==> exists|ids: Seq<u8>| #[trigger] framed(bytes@, ids) && ids.contains(2),
        found == Verdict::Sealed <==> exists|ids: Seq<u8>| #[trigger] framed(bytes@, ids) && !ids.contains(2),
{
    verdict(bytes)
}

} // verus!
