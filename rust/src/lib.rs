//! The program of wasm/watertight.wat in Rust, for comparison.
#![cfg_attr(target_arch = "wasm32", no_std)]

/// What the bytes are, with the numbers the program in WebAssembly text gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    NotAModule = 0,
    HasImportSection = 1,
    Sealed = 2,
}

/// Reads an unsigned LEB128 number of at most 32 bits, and gives it with the position after it.
pub fn number(bytes: &[u8], mut pos: usize) -> Option<(u32, usize)> {
    let mut value = 0;
    let mut shift = 0;
    loop {
        let byte = *bytes.get(pos)?;
        pos += 1;
        // The fifth byte has room for four more bits and for no byte after it.
        if shift == 28 && byte > 15 {
            return None;
        }
        value |= u32::from(byte & 127) << shift;
        if byte & 128 == 0 {
            return Some((value, pos));
        }
        shift += 7;
    }
}

/// Says whether the bytes are a header and whole sections, and whether one of them is an import section.
pub fn verdict(bytes: &[u8]) -> Verdict {
    if !bytes.starts_with(b"\0asm\x01\0\0\0") {
        return Verdict::NotAModule;
    }
    let mut pos = 8;
    let mut verdict = Verdict::Sealed;
    while pos < bytes.len() {
        let id = bytes[pos];
        let Some((size, content)) = number(bytes, pos + 1) else {
            return Verdict::NotAModule;
        };
        if size as usize > bytes.len() - content {
            return Verdict::NotAModule;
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
    /// The host has written `len` bytes from `start` on, and `start` isn't 0.
    #[unsafe(no_mangle)]
    unsafe extern "C" fn sealed(start: *const u8, len: usize) -> u32 {
        super::verdict(unsafe { core::slice::from_raw_parts(start, len) }) as u32
    }

    #[panic_handler]
    fn panic(_: &core::panic::PanicInfo) -> ! {
        core::arch::wasm32::unreachable()
    }
}
