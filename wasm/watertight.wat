;; Watertight: says whether a WebAssembly module is sealed: made of whole sections, none of them an import section.
;; The host writes the module's bytes to the start of $memory and calls "sealed" with their count.
(module
  (memory (export "memory") 1)

  ;; Reads an unsigned LEB128 number of at most 32 bits from the bytes $pos up to $end.
  ;; Gives the number and the position after it, or 0 0 when there is no such number.
  ;; Each byte adds seven bits. The five steps are written out, which runs faster in Wasmtime than a loop.
  (func $u32 (export "u32") (param $pos i32) (param $end i32) (result i32 i32)
    (local $value i32) (local $byte i32)
    (if (i32.ge_u (local.get $pos) (local.get $end))
      (then (return (i32.const 0) (i32.const 0))))
    (local.set $byte (i32.load8_u (local.get $pos)))
    (local.set $pos (i32.add (local.get $pos) (i32.const 1)))
    (local.set $value
      (i32.or (local.get $value)
        (i32.shl (i32.and (local.get $byte) (i32.const 127)) (i32.const 0))))
    (if (i32.lt_u (local.get $byte) (i32.const 128))
      (then (return (local.get $value) (local.get $pos))))

    (if (i32.ge_u (local.get $pos) (local.get $end))
      (then (return (i32.const 0) (i32.const 0))))
    (local.set $byte (i32.load8_u (local.get $pos)))
    (local.set $pos (i32.add (local.get $pos) (i32.const 1)))
    (local.set $value
      (i32.or (local.get $value)
        (i32.shl (i32.and (local.get $byte) (i32.const 127)) (i32.const 7))))
    (if (i32.lt_u (local.get $byte) (i32.const 128))
      (then (return (local.get $value) (local.get $pos))))

    (if (i32.ge_u (local.get $pos) (local.get $end))
      (then (return (i32.const 0) (i32.const 0))))
    (local.set $byte (i32.load8_u (local.get $pos)))
    (local.set $pos (i32.add (local.get $pos) (i32.const 1)))
    (local.set $value
      (i32.or (local.get $value)
        (i32.shl (i32.and (local.get $byte) (i32.const 127)) (i32.const 14))))
    (if (i32.lt_u (local.get $byte) (i32.const 128))
      (then (return (local.get $value) (local.get $pos))))

    (if (i32.ge_u (local.get $pos) (local.get $end))
      (then (return (i32.const 0) (i32.const 0))))
    (local.set $byte (i32.load8_u (local.get $pos)))
    (local.set $pos (i32.add (local.get $pos) (i32.const 1)))
    (local.set $value
      (i32.or (local.get $value)
        (i32.shl (i32.and (local.get $byte) (i32.const 127)) (i32.const 21))))
    (if (i32.lt_u (local.get $byte) (i32.const 128))
      (then (return (local.get $value) (local.get $pos))))

    (if (i32.ge_u (local.get $pos) (local.get $end))
      (then (return (i32.const 0) (i32.const 0))))
    (local.set $byte (i32.load8_u (local.get $pos)))
    (local.set $pos (i32.add (local.get $pos) (i32.const 1)))
    ;; The fifth byte has room for four more bits and for no byte after it.
    (if (i32.gt_u (local.get $byte) (i32.const 15))
      (then (return (i32.const 0) (i32.const 0))))
    (local.set $value
      (i32.or (local.get $value)
        (i32.shl (i32.and (local.get $byte) (i32.const 127)) (i32.const 28))))
    (local.get $value)
    (local.get $pos))

  ;; 0: the bytes are not a header and whole sections. 1: there is an import section. 2: sealed.
  (func $sealed (export "sealed") (param $len i32) (result i32)
    (local $pos i32) (local $size i32) (local $id i32) (local $verdict i32)
    (if (i32.lt_u (local.get $len) (i32.const 8))
      (then (return (i32.const 0))))
    ;; The magic number, "\00asm", and version 1, both little-endian.
    (if (i32.ne (i32.load (i32.const 0)) (i32.const 0x6d736100))
      (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 4)) (i32.const 1))
      (then (return (i32.const 0))))
    (local.set $pos (i32.const 8))
    (local.set $verdict (i32.const 2))
    (loop $section
      (if (i32.eq (local.get $pos) (local.get $len))
        (then (return (local.get $verdict))))
      (local.set $id (i32.load8_u (local.get $pos)))
      (call $u32 (i32.add (local.get $pos) (i32.const 1)) (local.get $len))
      (local.set $pos)
      (local.set $size)
      (if (i32.eqz (local.get $pos))
        (then (return (i32.const 0))))
      (if (i32.gt_u (local.get $size) (i32.sub (local.get $len) (local.get $pos)))
        (then (return (i32.const 0))))
      (if (i32.eq (local.get $id) (i32.const 2))
        (then (local.set $verdict (i32.const 1))))
      (local.set $pos (i32.add (local.get $pos) (local.get $size)))
      (br $section))
    (unreachable)))
