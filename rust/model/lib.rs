//! wasm/watertight.wat proven in Verus, on a small model of WebAssembly.
#![allow(unreachable_code, reason = "the program ends in an instruction that nothing reaches")]

#[path = "../src/reader.rs"]
mod reader;
#[path = "../src/spec.rs"]
mod spec;
mod machine;
mod text;

/// Runs the program on each input of a file, a length of four bytes before each, and prints the answers as digits.
fn main() {
    let inputs = std::fs::read(std::env::args().nth(1).expect("a file of inputs")).expect("the inputs can be read");
    let mut answers = String::new();
    let mut rest = &inputs[..];
    while let Some((length, after)) = rest.split_first_chunk::<4>() {
        let (bytes, next) = after.split_at(u32::from_le_bytes(*length) as usize);
        answers.push(char::from(b'0' + text::sealed(bytes, bytes.len() as u32) as u8));
        rest = next;
    }
    print!("{answers}");
}
