//! The program of wasm/watertight.wat in Rust, for comparison.
//! Verus reads the lines under `verus_keep_ghost` and proves the program. The compiler skips them.
#![cfg_attr(target_arch = "wasm32", no_std)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(verus_keep_ghost)]
mod reader;
#[cfg(verus_keep_ghost)]
mod spec;
#[cfg(verus_keep_ghost)]
use {reader::*, spec::*, vstd::arithmetic::power2::pow2, vstd::prelude::*};

/// What the bytes are, with the numbers the program in WebAssembly text gives.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    NotAModule = 0,
    HasImportSection = 1,
    Sealed = 2,
}

/// Reads an unsigned LEB128 number of at most 32 bits, and gives it with the position after it.
#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    ensures
        match found {
            Some((value, end)) => start < end <= bytes@.len()
                && is_number(32, bytes@.subrange(start as int, end as int), value as nat),
            None => forall|end: int, value: nat| start <= end <= bytes@.len()
                ==> !#[trigger] is_number(32, bytes@.subrange(start as int, end), value),
        },
))]
pub fn number(bytes: &[u8], start: usize) -> Option<(u32, usize)> {
    let mut pos = start;
    let mut value: u32 = 0;
    let mut shift: u32 = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        powers();
        if start <= bytes@.len() {
            numbers_from(bytes@, start as int);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= pos,
            start <= bytes@.len() ==> pos <= bytes@.len(),
            start > bytes@.len() ==> pos == start,
            shift == 0 || shift == 7 || shift == 14 || shift == 21 || shift == 28,
            value < pow2(shift as nat),
            start <= bytes@.len() ==> read(32, bytes@.skip(start as int)) == match read((32 - shift) as nat, bytes@.skip(pos as int)) {
                Some((m, k)) => Some(((value + pow2(shift as nat) * m) as nat, (pos - start + k) as nat)),
                None => None,
            },
        decreases 28 - shift,
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof! {
            powers();
            if start <= bytes@.len() {
                numbers_from(bytes@, start as int);
            }
        }
        if pos >= bytes.len() {
            return None;
        }
        let byte = bytes[pos];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.skip(pos as int).skip(1) =~= bytes@.skip(pos + 1));
            assert(byte & 128 == 0 <==> byte < 128) by (bit_vector);
            assert(byte & 127 == if byte < 128 { byte } else { (byte - 128) as u8 }) by (bit_vector);
        }
        pos += 1;
        // The fifth byte has room for four more bits and for no byte after it.
        if shift == 28 && byte > 15 {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            or_adds(value, (byte & 127) as u32, shift);
            if let Some((m, _)) = read((25 - shift) as nat, bytes@.skip(pos as int)) {
                step(value as int, pow2(shift as nat) as int, (byte & 127) as int, m as int);
            }
        }
        value |= u32::from(byte & 127) << shift;
        if byte & 128 == 0 {
            return Some((value, pos));
        }
        shift += 7;
    }
}

/// Says whether the bytes are a header and whole sections, and whether one of them is an import section.
#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    ensures
        found == Verdict::Sealed <==> sealed(bytes@),
        found == Verdict::HasImportSection <==> has_import_section(bytes@),
))]
pub fn verdict(bytes: &[u8]) -> Verdict {
    if bytes.len() < 8
        || bytes[0] != 0
        || bytes[1] != b'a'
        || bytes[2] != b's'
        || bytes[3] != b'm'
        || bytes[4] != 1
        || bytes[5] != 0
        || bytes[6] != 0
        || bytes[7] != 0
    {
        return Verdict::NotAModule;
    }
    let mut pos = 8;
    let mut verdict = Verdict::Sealed;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.take(8) =~= header());
        scan_decides(bytes@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            8 <= pos <= bytes@.len(),
            verdict != Verdict::NotAModule,
            sealed(bytes@) <==> (scan(bytes@.skip(8)) matches Some(ids) && !ids.contains(2)),
            has_import_section(bytes@) <==> (scan(bytes@.skip(8)) matches Some(ids) && ids.contains(2)),
            match scan(bytes@.skip(pos as int)) {
                Some(rest) => scan(bytes@.skip(8)) matches Some(ids)
                    && (ids.contains(2) <==> verdict == Verdict::HasImportSection || rest.contains(2)),
                None => scan(bytes@.skip(8)) is None,
            },
        decreases bytes@.len() - pos,
    ))]
    while pos < bytes.len() {
        let id = bytes[pos];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.skip(pos as int).skip(1) =~= bytes@.skip(pos + 1));
            numbers_from(bytes@, pos + 1);
        }
        let Some((size, content)) = number(bytes, pos + 1) else {
            return Verdict::NotAModule;
        };
        if size as usize > bytes.len() - content {
            return Verdict::NotAModule;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let next = bytes@.skip(content + size);
            assert(bytes@.skip(pos as int).skip(content + size - pos) =~= next);
            if let Some(rest) = scan(next) {
                first_or_rest(id, rest);
            }
        }
        if id == 2 {
            verdict = Verdict::HasImportSection;
        }
        pos = content + size as usize;
    }
    verdict
}

#[cfg(target_arch = "wasm32")]
mod export {
    /// # Safety
    /// `start` isn't 0 and `len` is less than 2 GiB. The `len` bytes from `start` on lie inside the memory, without wrapping around its end.
    /// They belong to one allocation, or to memory the host has set aside for them, all of them are written, and nothing changes them during the call.
    #[unsafe(no_mangle)]
    unsafe extern "C" fn sealed(start: *const u8, len: usize) -> u32 {
        super::verdict(unsafe { core::slice::from_raw_parts(start, len) }) as u32
    }

    #[panic_handler]
    fn panic(_: &core::panic::PanicInfo) -> ! {
        core::arch::wasm32::unreachable()
    }
}
