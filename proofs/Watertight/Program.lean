import Interpreter.Wasm.SmallStep
import Interpreter.Wasm.Decoder.ProofEval

/-! # The program that wasm/watertight.wat holds

The proofs are about the instructions written out here. `program_is_source` proves that Talos's decoder reads
exactly these from the file, so a change of the file breaks the proofs. -/

kernel_decoder

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Watertight
open Wasm

/-- The text of the program, read from its file. -/
def source : String := include_str "../../wasm/watertight.wat"

def giveUp : Program := [.const 0, .const 0, .ret]

/-- One byte of the number in `u32`, before the last one. Locals: 0 pos, 1 end, 2 value, 3 byte. -/
def u32Step (shift : UInt32) (rest : Program) : Program :=
  .localGet 0 :: .localGet 1 :: .geU :: .iff 0 0 giveUp [] [] [] ::
  .localGet 0 :: .load8U 0 :: .localSet 3 ::
  .localGet 0 :: .const 1 :: .add :: .localSet 0 ::
  .localGet 2 :: .localGet 3 :: .const 127 :: .and :: .const shift :: .shl :: .or :: .localSet 2 ::
  .localGet 3 :: .const 128 :: .ltU :: .iff 0 0 [.localGet 2, .localGet 0, .ret] [] [] [] :: rest

/-- The fifth byte. -/
def u32Last : Program := [
  .localGet 0, .localGet 1, .geU, .iff 0 0 giveUp [] [] [],
  .localGet 0, .load8U 0, .localSet 3,
  .localGet 0, .const 1, .add, .localSet 0,
  .localGet 3, .const 15, .gtU, .iff 0 0 giveUp [] [] [],
  .localGet 2, .localGet 3, .const 127, .and, .const 28, .shl, .or, .localSet 2,
  .localGet 2, .localGet 0]

def u32Function : Function :=
  { params := [.i32, .i32], locals := [.i32, .i32],
    body := u32Step 0 (u32Step 7 (u32Step 14 (u32Step 21 u32Last))), results := [.i32, .i32] }

/-- One turn of the loop in `sealed`. Locals: 0 len, 1 pos, 2 size, 3 id, 4 verdict. -/
def sealedLoop : Program := [
  .localGet 1, .localGet 0, .eq, .iff 0 0 [.localGet 4, .ret] [] [] [],
  .localGet 1, .load8U 0, .localSet 3,
  .localGet 1, .const 1, .add, .localGet 0, .call 0, .localSet 1, .localSet 2,
  .localGet 1, .eqz, .iff 0 0 [.const 0, .ret] [] [] [],
  .localGet 2, .localGet 0, .localGet 1, .sub, .gtU, .iff 0 0 [.const 0, .ret] [] [] [],
  .localGet 3, .const 2, .eq, .iff 0 0 [.const 1, .localSet 4] [] [] [],
  .localGet 1, .localGet 2, .add, .localSet 1, .br 0]

def sealedFunction : Function :=
  { params := [.i32], locals := [.i32, .i32, .i32, .i32],
    body := [
      .localGet 0, .const 8, .ltU, .iff 0 0 [.const 0, .ret] [] [] [],
      .const 0, .load32 0, .const 1836278016, .ne, .iff 0 0 [.const 0, .ret] [] [] [],
      .const 4, .load32 0, .const 1, .ne, .iff 0 0 [.const 0, .ret] [] [] [],
      .const 8, .localSet 1, .const 2, .localSet 4,
      .loop 0 0 sealedLoop [] [], .unreachable],
    results := [.i32] }

def program : Module :=
  { funcs := [u32Function, sealedFunction]
    exports := [{ name := "u32", funcIdx := 0 }, { name := "sealed", funcIdx := 1 }]
    memory := some { pagesMin := 1, pagesMax := none, data := [], is64 := false }
    memoryExports := [("memory", 0)] }

theorem program_is_source : Decoder.Wat.decode source = .ok program := by
  cbv

end Watertight
