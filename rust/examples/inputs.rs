//! Prints the inputs on which every version of the program has to give the same answer, each after its length in four bytes.
use std::io::Write;

const HEADER: &[u8] = b"\0asm\x01\0\0\0";
const TELLING: [u8; 9] = [0x00, 0x01, 0x02, 0x03, 0x0F, 0x10, 0x7F, 0x80, 0xFF];

fn put(out: &mut Vec<u8>, input: &[u8]) {
    out.extend((input.len() as u32).to_le_bytes());
    out.extend(input);
}

/// Every string of up to `left` more of the telling bytes.
fn grow(out: &mut Vec<u8>, input: &mut Vec<u8>, left: u32) {
    put(out, input);
    if left > 0 {
        for byte in TELLING {
            input.push(byte);
            grow(out, input, left - 1);
            input.pop();
        }
    }
}

fn main() {
    let mut out = Vec::new();
    // Up to six bytes after a header, so numbers of five bytes and the byte after them too.
    grow(&mut out, &mut HEADER.to_vec(), 6);
    // The program's own bytes, cut short at each place and with each byte set to each value.
    let own = std::fs::read(std::env::args().nth(1).expect("the built program")).expect("the program can be read");
    for cut in 0..=own.len() {
        put(&mut out, &own[..cut]);
    }
    for place in 0..own.len() {
        let mut changed = own.clone();
        for byte in 0..=255 {
            changed[place] = byte;
            put(&mut out, &changed);
        }
    }
    std::io::stdout().write_all(&out).expect("the inputs can be written");
}
