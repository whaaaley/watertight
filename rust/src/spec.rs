//! What the right answers are, definition for definition as in proofs/Watertight/Spec.lean.
//! Nothing here knows how the program works, and nothing of it is in the built program.
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The bytes are the unsigned LEB128 number `value` of at most `n` bits.
pub open spec fn is_number(n: nat, bytes: Seq<u8>, value: nat) -> bool
    decreases bytes.len(),
{
    bytes.len() > 0 && if bytes[0] < 128 {
        bytes.len() == 1 && bytes[0] < pow2(n) && value == bytes[0]
    } else {
        n > 7 && exists|m: nat| value == #[trigger] before(bytes[0], m) && is_number((n - 7) as nat, bytes.skip(1), m)
    }
}

/// The number whose first byte is `byte`, a byte of 128 or more, and whose other bytes are the number `m`.
pub open spec fn before(byte: u8, m: nat) -> int {
    128 * m + (byte - 128)
}

/// The bytes are whole sections with these ids: one byte for the id, a `u32` for the size, and that many bytes.
pub open spec fn are_sections(bytes: Seq<u8>, ids: Seq<u8>) -> bool
    decreases ids.len(),
{
    if ids.len() == 0 {
        bytes.len() == 0
    } else {
        exists|size: Seq<u8>, content: Seq<u8>, rest: Seq<u8>|
            bytes == seq![ids[0]] + size + content + rest && #[trigger] is_section(size, content, rest)
                && are_sections(rest, ids.skip(1))
    }
}

/// The size of a section is the count of its bytes. `rest` is what follows it.
pub open spec fn is_section(size: Seq<u8>, content: Seq<u8>, rest: Seq<u8>) -> bool {
    is_number(32, size, content.len())
}

/// The magic number `\0asm` and version 1.
pub open spec fn header() -> Seq<u8> {
    seq![0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
}

/// The bytes are a header and whole sections with these ids.
pub open spec fn framed(bytes: Seq<u8>, ids: Seq<u8>) -> bool {
    exists|sections: Seq<u8>| bytes == header() + sections && #[trigger] are_sections(sections, ids)
}

/// Whole sections, and none is an import section, whose id is 2.
pub open spec fn sealed(bytes: Seq<u8>) -> bool {
    exists|ids: Seq<u8>| #[trigger] framed(bytes, ids) && !ids.contains(2)
}

/// Whole sections, and at least one is an import section.
pub open spec fn has_import_section(bytes: Seq<u8>) -> bool {
    exists|ids: Seq<u8>| #[trigger] framed(bytes, ids) && ids.contains(2)
}

} // verus!
