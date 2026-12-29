use watertight::Verdict::{HasImportSection, NotAModule, Sealed};
use watertight::{number, verdict};

const HEADER: [u8; 8] = *b"\0asm\x01\0\0\0";

fn module(sections: &[u8]) -> Vec<u8> {
    [&HEADER, sections].concat()
}

#[test]
fn numbers() {
    assert_eq!(number(&[0x05], 0), Some((5, 1)));
    assert_eq!(number(&[9, 0xE5, 0x8E, 0x26], 1), Some((624_485, 4)));
    assert_eq!(number(&[0x80, 0x00], 0), Some((0, 2)));
    assert_eq!(number(&[0xFF, 0xFF, 0xFF, 0xFF, 0x0F], 0), Some((u32::MAX, 5)));
}

#[test]
fn no_number() {
    assert_eq!(number(&[], 0), None);
    assert_eq!(number(&[0x80], 0), None);
    assert_eq!(number(&[1], 7), None);
    assert_eq!(number(&[0xFF, 0xFF, 0xFF, 0xFF, 0x10], 0), None);
    assert_eq!(number(&[0x80, 0x80, 0x80, 0x80, 0x80, 0x00], 0), None);
}

#[test]
fn modules() {
    assert_eq!(verdict(&HEADER), Sealed);
    assert_eq!(verdict(&module(&[1, 1, 0])), Sealed);
    assert_eq!(verdict(&module(&[2, 1, 0])), HasImportSection);
    assert_eq!(verdict(&module(&[2, 0, 1, 1, 0])), HasImportSection);
}

#[test]
fn broken_modules() {
    assert_eq!(verdict(&[]), NotAModule);
    assert_eq!(verdict(&HEADER[..7]), NotAModule);
    assert_eq!(verdict(b"\0asm\x02\0\0\0"), NotAModule);
    assert_eq!(verdict(&module(&[1])), NotAModule);
    assert_eq!(verdict(&module(&[1, 2, 0])), NotAModule);
    assert_eq!(verdict(&module(&[2, 0, 1, 2, 0])), NotAModule);
    assert_eq!(verdict(&module(&[1, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F])), NotAModule);
}
