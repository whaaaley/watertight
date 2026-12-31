//! The native side of tests/speed.wat, over the same input: speed_bench <small|large> <rounds>, or speed_bench answers < inputs
use std::hint::black_box;
use std::io::{Read, Write};
use watertight::{Verdict, verdict};

/// The answers to the inputs that tests/batch.wat asks about, as digits.
fn answers() {
    let mut inputs = Vec::new();
    std::io::stdin().read_to_end(&mut inputs).expect("the inputs can be read");
    let mut said = Vec::new();
    let mut rest = inputs.as_slice();
    while let Some((len, after)) = rest.split_first_chunk::<4>() {
        let (input, next) = after.split_at(u32::from_le_bytes(*len) as usize);
        said.push(match verdict(input) {
            Verdict::NotAModule => b'0',
            Verdict::HasImportSection => b'1',
            Verdict::Sealed => b'2',
        });
        rest = next;
    }
    std::io::stdout().write_all(&said).expect("the answers can be written");
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if arguments[0] == "answers" {
        return answers();
    }
    let section = match arguments[0].as_str() {
        "small" => vec![0, 0x81, 0x80, 0x80, 0x80, 0x00, 0],
        "large" => [vec![0, 0x80, 0x20], vec![0; 4096]].concat(),
        other => panic!("speed: no input is called {other}"),
    };
    let bytes = [b"\0asm\x01\0\0\0".to_vec(), section.repeat((32 << 20) / section.len())].concat();
    let rounds: u32 = arguments[1].parse().expect("a number of rounds");
    for _ in 0..rounds {
        assert_eq!(verdict(black_box(&bytes)), Verdict::Sealed);
    }
}
