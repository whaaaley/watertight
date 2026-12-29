;; Asks one version of the program about many inputs. Standard input holds each input after its length in four bytes.
;; Prints the answers as digits, in the order of the inputs. `scripts/check` fills in what START and ARGUMENTS stand for.
(module
  (import "program" "memory" (memory $theirs 1))
  (import "program" "sealed" (func $sealed (param START) (result i32)))
  (import "wasi_snapshot_preview1" "fd_read" (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (memory $own (export "memory") 2048)
  (func (export "_start")
    (local $end i32) (local $came i32) (local $at i32) (local $len i32) (local $said i32)
    (drop (memory.grow $theirs (i32.const 1)))
    (local.set $end (i32.const 16))
    (loop $more
      (i32.store $own (i32.const 0) (local.get $end))
      (i32.store $own (i32.const 4) (i32.sub (i32.const 134217728) (local.get $end)))
      (if (call $fd_read (i32.const 0) (i32.const 0) (i32.const 1) (i32.const 8)) (then (unreachable)))
      (local.set $came (i32.load $own (i32.const 8)))
      (local.set $end (i32.add (local.get $end) (local.get $came)))
      (br_if $more (local.get $came)))
    (local.set $at (i32.const 16))
    (local.set $said (i32.const 16))
    (loop $next
      (if (i32.lt_u (local.get $at) (local.get $end))
        (then
          (local.set $len (i32.load $own (local.get $at)))
          (local.set $at (i32.add (local.get $at) (i32.const 4)))
          (memory.copy $theirs $own (i32.const PLACE) (local.get $at) (local.get $len))
          (local.set $at (i32.add (local.get $at) (local.get $len)))
          (i32.store8 $own (local.get $said) (i32.add (i32.const 48) (call $sealed ARGUMENTS)))
          (local.set $said (i32.add (local.get $said) (i32.const 1)))
          (br $next))))
    (local.set $at (i32.const 16))
    (loop $rest
      (i32.store $own (i32.const 0) (local.get $at))
      (i32.store $own (i32.const 4) (i32.sub (local.get $said) (local.get $at)))
      (if (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)) (then (unreachable)))
      (local.set $at (i32.add (local.get $at) (i32.load $own (i32.const 8))))
      (br_if $rest (i32.lt_u (local.get $at) (local.get $said))))))
