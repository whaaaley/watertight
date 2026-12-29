/-! # What the right answers are

Nothing here knows how the program works. The grammars are those of the official specification,
<https://webassembly.github.io/spec/core/binary/>. -/

namespace Watertight

/-- The `k` bytes of a memory from `p` on. -/
def take (b : Nat → UInt8) (p : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => b p :: take b (p + 1) k

/-- `U n bytes value`: the bytes are the unsigned LEB128 number `value` of at most `n` bits.
The specification writes it as
`uN ::= b:byte ⇒ b (if b < 2^7 ∧ b < 2^N) | b:byte m:u(N-7) ⇒ 2^7·m + (b - 2^7) (if b ≥ 2^7 ∧ N > 7)`. -/
inductive U : Nat → List UInt8 → Nat → Prop
  | last {n : Nat} {b : UInt8} :
      b.toNat < 2 ^ 7 → b.toNat < 2 ^ n → U n [b] b.toNat
  | more {n : Nat} {b : UInt8} {bytes : List UInt8} {m : Nat} :
      b.toNat ≥ 2 ^ 7 → n > 7 → U (n - 7) bytes m →
      U n (b :: bytes) (2 ^ 7 * m + (b.toNat - 2 ^ 7))

/-- `Sections bytes ids`: the bytes are whole sections with these ids.
A section is one byte for its id, a `u32` for its size, and that many bytes. -/
inductive Sections : List UInt8 → List UInt8 → Prop
  | none : Sections [] []
  | one {id : UInt8} {size content rest ids : List UInt8} :
      U 32 size content.length → Sections rest ids →
      Sections (id :: (size ++ content ++ rest)) (id :: ids)

/-- The magic number `\0asm` and version 1. -/
def header : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- The bytes are a header and whole sections with these ids. -/
def Framed (bytes ids : List UInt8) : Prop :=
  ∃ sections, bytes = header ++ sections ∧ Sections sections ids

/-- The id of the import section. -/
def importId : UInt8 := 2

/-- Whole sections, and none is an import section. -/
def Sealed (bytes : List UInt8) : Prop :=
  ∃ ids, Framed bytes ids ∧ importId ∉ ids

/-- Whole sections, and at least one is an import section. -/
def HasImportSection (bytes : List UInt8) : Prop :=
  ∃ ids, Framed bytes ids ∧ importId ∈ ids

end Watertight
