;; Has one version of the program read 32 MiB of sections many times, for hyperfine.
;; `scripts/check` fills in what START, PLACE and ARGUMENTS stand for.
(module
  (import "program" "memory" (memory 1))
  (import "program" "sealed" (func $sealed (param START) (result i32)))
  ;; Sections of $size bytes, whose first eight are $head. No round at all leaves starting and laying out the input.
  (func $run (param $size i32) (param $head i64) (param $rounds i32)
    (local $at i32) (local $len i32)
    (if (i32.eq (memory.grow (i32.const 1024)) (i32.const -1)) (then (unreachable)))
    (local.set $len (i32.add (i32.const 8) (i32.mul (local.get $size) (i32.div_u (i32.const 33554432) (local.get $size)))))
    (i64.store (i32.const PLACE) (i64.const 0x16d736100))
    (local.set $at (i32.const 8))
    (loop $fill
      (i64.store (i32.add (i32.const PLACE) (local.get $at)) (local.get $head))
      (local.set $at (i32.add (local.get $at) (local.get $size)))
      (br_if $fill (i32.lt_u (local.get $at) (local.get $len))))
    (loop $round
      (if (local.get $rounds)
        (then
          (if (i32.ne (call $sealed ARGUMENTS) (i32.const 2)) (then (unreachable)))
          (local.set $rounds (i32.sub (local.get $rounds) (i32.const 1)))
          (br $round)))))
  ;; Seven bytes each, with a size that takes five.
  (func (export "small") (param $rounds i32) (call $run (i32.const 7) (i64.const 0x0000008080808100) (local.get $rounds)))
  ;; 4 KiB of content each.
  (func (export "large") (param $rounds i32) (call $run (i32.const 4099) (i64.const 0x208000) (local.get $rounds))))
