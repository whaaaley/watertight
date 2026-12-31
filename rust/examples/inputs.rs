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

/// Inputs that fill one page of memory: one long section, and behind it every string of up to three telling bytes, or a section cut short at each place.
fn edge(out: &mut Vec<u8>) {
    let mut tails = Vec::new();
    grow(&mut tails, &mut Vec::new(), 3);
    for id in [0, 2] {
        let section = [id, 0x81, 0x80, 0x80, 0x80, 0, 0];
        for cut in 0..=section.len() {
            put(&mut tails, &section[..cut]);
        }
    }
    let mut rest = tails.as_slice();
    while let Some((len, after)) = rest.split_first_chunk::<4>() {
        let (tail, next) = after.split_at(u32::from_le_bytes(*len) as usize);
        let size = 65536 - HEADER.len() - 4 - tail.len();
        let mut input = HEADER.to_vec();
        input.extend([0, size as u8 | 0x80, (size >> 7) as u8 | 0x80, (size >> 14) as u8]);
        input.resize(65536 - tail.len(), 0);
        input.extend(tail);
        put(out, &input);
        rest = next;
    }
}

/// 32 MiB of tiny sections: sealed, with an import section at the end, and with the last section cut short.
fn large(out: &mut Vec<u8>) {
    let section = [0, 0x81, 0x80, 0x80, 0x80, 0, 0];
    let mut input = [HEADER.to_vec(), section.repeat((32 << 20) / section.len())].concat();
    put(out, &input);
    let last = input.len() - section.len();
    input[last] = 2;
    put(out, &input);
    input[last] = 0;
    put(out, &input[..input.len() - 1]);
}

fn main() {
    let mut out = Vec::new();
    let asked = std::env::args().nth(1).expect("large, edge or the built program");
    if asked == "large" || asked == "edge" {
        if asked == "large" { large(&mut out) } else { edge(&mut out) }
        std::io::stdout().write_all(&out).expect("the inputs can be written");
        return;
    }
    // Up to six bytes after a header, so numbers of five bytes and the byte after them too.
    grow(&mut out, &mut HEADER.to_vec(), 6);
    // The program's own bytes, cut short at each place and with each byte set to each value.
    let own = std::fs::read(asked).expect("the program can be read");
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
