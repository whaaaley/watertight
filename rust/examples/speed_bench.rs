//! The native side of tests/speed.wat, over the same input: speed_bench <small|large> <rounds>
use std::hint::black_box;
use watertight::{Verdict, verdict};

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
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
