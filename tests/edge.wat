;; Asks one version of the program about inputs that end where the memory ends, so that reading one byte too many stops it. The input has to stay as it was.
;; Standard input holds each input after its length in four bytes. Prints the answers as digits, in the order of the inputs.
;; `scripts/check` fills in what START, PLACE and ARGUMENTS stand for. PLACE is how many pages the memory grows first.
(module
  (import "program" "memory" (memory $theirs 1))
  (import "program" "sealed" (func $sealed (param START) (result i32)))
  (import "wasi_snapshot_preview1" "fd_read" (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (memory $own (export "memory") 2)
  ;; Reads $len bytes to $at, or fewer where the input ends. Gives how many.
  (func $read (param $at i32) (param $len i32) (result i32)
    (local $came i32)
    (loop $more
      (i32.store $own (i32.const 0) (i32.add (local.get $at) (local.get $came)))
      (i32.store $own (i32.const 4) (i32.sub (local.get $len) (local.get $came)))
      (if (call $fd_read (i32.const 0) (i32.const 0) (i32.const 1) (i32.const 8)) (then (unreachable)))
      (local.set $came (i32.add (local.get $came) (i32.load $own (i32.const 8))))
      (br_if $more (i32.and (i32.ne (i32.load $own (i32.const 8)) (i32.const 0)) (i32.lt_u (local.get $came) (local.get $len)))))
    (local.get $came))
  (func (export "_start")
    (local $len i32) (local $place i32) (local $verdict i32) (local $byte i32)
    (if (i32.eq (memory.grow $theirs (i32.const PLACE)) (i32.const -1)) (then (unreachable)))
    (loop $next
      (if (call $read (i32.const 12) (i32.const 4))
        (then
          (local.set $len (i32.load $own (i32.const 12)))
          (if (i32.ne (call $read (i32.const 16) (local.get $len)) (local.get $len)) (then (unreachable)))
          (local.set $place (i32.sub (i32.shl (memory.size $theirs) (i32.const 16)) (local.get $len)))
          (memory.copy $theirs $own (local.get $place) (i32.const 16) (local.get $len))
          (local.set $verdict (call $sealed ARGUMENTS))
          (if (i32.gt_u (local.get $verdict) (i32.const 2)) (then (unreachable)))
          (local.set $byte (i32.const 0))
          (loop $compare
            (if (i32.ne (i32.load8_u $theirs (i32.add (local.get $place) (local.get $byte))) (i32.load8_u $own offset=16 (local.get $byte))) (then (unreachable)))
            (local.set $byte (i32.add (local.get $byte) (i32.const 1)))
            (br_if $compare (i32.lt_u (local.get $byte) (local.get $len))))
          (i32.store8 $own (i32.const 12) (i32.add (i32.const 48) (local.get $verdict)))
          (i32.store $own (i32.const 0) (i32.const 12))
          (i32.store $own (i32.const 4) (i32.const 1))
          (if (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)) (then (unreachable)))
          (br $next))))))
