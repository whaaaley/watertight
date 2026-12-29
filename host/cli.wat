;; Gives standard input to watertight and prints its answer: scripts/seal <file.wasm>
;; It is the only part that touches the outside, through WASI. Watertight itself imports nothing.
(module
  (import "watertight" "memory" (memory 1))
  (import "watertight" "sealed" (func $sealed (param $len i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_read" (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  ;; WASI reads and writes the memory that its caller exports.
  (export "memory" (memory 0))

  (data $not_a_module "not a module\n")
  (data $has_import "has an import section\n")
  (data $is_sealed "sealed\n")
  (data $unread "the file can't be read whole\n")

  ;; Prints the first $size bytes of the memory to $to and ends with $code, or with 13 when they can't all be printed.
  ;; Wasmtime itself ends with 1 when it can't start, so no answer has a code below 10. scripts/seal turns them into its own.
  (func $end (param $to i32) (param $size i32) (param $code i32)
    (local $at i32)
    (loop $rest
      (i32.store (i32.const 64) (local.get $at))
      (i32.store (i32.const 68) (i32.sub (local.get $size) (local.get $at)))
      (if (call $fd_write (local.get $to) (i32.const 64) (i32.const 1) (i32.const 72))
        (then (call $exit (i32.const 13))))
      (if (i32.eqz (i32.load (i32.const 72)))
        (then (call $exit (i32.const 13))))
      (local.set $at (i32.add (local.get $at) (i32.load (i32.const 72))))
      (br_if $rest (i32.lt_u (local.get $at) (local.get $size))))
    (call $exit (local.get $code)))

  (func (export "_start")
    (local $len i32) (local $room i32) (local $place i32) (local $answer i32)
    (loop $more
      ;; The last 16 bytes tell WASI where to read to, and take back how much came.
      (local.set $place (i32.sub (i32.mul (memory.size) (i32.const 65536)) (i32.const 16)))
      (local.set $room (i32.sub (local.get $place) (local.get $len)))
      (if (i32.eqz (local.get $room))
        (then
          ;; A mebibyte more, or one page once that much is no longer to be had.
          (if (i32.eq (memory.grow (i32.const 16)) (i32.const -1))
            (then
              (if (i32.eq (memory.grow (i32.const 1)) (i32.const -1))
                (then
                  (memory.init $unread (i32.const 0) (i32.const 0) (i32.const 29))
                  (call $end (i32.const 2) (i32.const 29) (i32.const 13))))))
          (br $more)))
      (i32.store (local.get $place) (local.get $len))
      (i32.store offset=4 (local.get $place) (local.get $room))
      (if (call $fd_read (i32.const 0) (local.get $place) (i32.const 1) (i32.add (local.get $place) (i32.const 8)))
        (then
          (memory.init $unread (i32.const 0) (i32.const 0) (i32.const 29))
          (call $end (i32.const 2) (i32.const 29) (i32.const 13))))
      (local.set $room (i32.load offset=8 (local.get $place)))
      (local.set $len (i32.add (local.get $len) (local.get $room)))
      (br_if $more (local.get $room)))
    (local.set $answer (call $sealed (local.get $len)))
    (if (i32.eq (local.get $answer) (i32.const 2))
      (then
        (memory.init $is_sealed (i32.const 0) (i32.const 0) (i32.const 7))
        (call $end (i32.const 1) (i32.const 7) (i32.const 10))))
    (if (i32.eq (local.get $answer) (i32.const 1))
      (then
        (memory.init $has_import (i32.const 0) (i32.const 0) (i32.const 22))
        (call $end (i32.const 1) (i32.const 22) (i32.const 11))))
    (memory.init $not_a_module (i32.const 0) (i32.const 0) (i32.const 13))
    (call $end (i32.const 1) (i32.const 13) (i32.const 12))))
