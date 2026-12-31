//! The instructions of wasm/watertight.wat on the machine in machine.rs, with their proof.
//! `scripts/check model` holds them to the file: without the proof, these lines are what translate.mjs makes of it.
use crate::machine::*;
use crate::reader::*;
use crate::spec::*;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// What is read before `at`: `value` holds the bits below `shift`, and the rest of the number begins at `at`.
#[verifier::opaque]
pub open spec fn so_far(bytes: Seq<u8>, pos: int, at: int, value: u32, shift: u32) -> bool {
    &&& 0 <= pos <= at <= bytes.len()
    &&& shift == 0 || shift == 7 || shift == 14 || shift == 21 || shift == 28
    &&& value < pow2(shift as nat)
    &&& read(32, bytes.skip(pos)) == match read((32 - shift) as nat, bytes.skip(at)) {
        Some((v, k)) => Some(((value + pow2(shift as nat) * v) as nat, (at - pos + k) as nat)),
        None => None,
    }
}

proof fn begins_at(bytes: Seq<u8>, pos: int)
    requires
        0 <= pos <= bytes.len(),
    ensures
        so_far(bytes, pos, pos, 0, 0),
{
    reveal(so_far);
    powers();
}

/// There is no number when the bytes end too early or the fifth is too large.
proof fn stops(bytes: Seq<u8>, pos: int, at: int, value: u32, shift: u32)
    requires
        pos <= bytes.len() ==> so_far(bytes, pos, at, value, shift),
        at >= bytes.len() || shift == 28 && bytes[at] > 15,
    ensures
        pos <= bytes.len() ==> read(32, bytes.skip(pos)) is None,
{
    reveal(so_far);
    powers();
}

/// The byte at `at` ends the number or leaves the rest to the next step.
proof fn goes_on(bytes: Seq<u8>, pos: int, at: int, value: u32, shift: u32, byte: u32)
    requires
        so_far(bytes, pos, at, value, shift),
        at < bytes.len(),
        byte == bytes[at],
        shift == 28 ==> byte <= 15,
    ensures
        byte < 128 ==> read(32, bytes.skip(pos)) == Some(((value | (byte & 127) << shift) as nat, (at + 1 - pos) as nat)),
        byte >= 128 ==> so_far(bytes, pos, at + 1, value | (byte & 127) << shift, (shift + 7) as u32),
{
    reveal(so_far);
    powers();
    low_bits(byte);
    assert(bytes.skip(at).skip(1) =~= bytes.skip(at + 1));
    or_adds(value, byte & 127, shift);
    if let Some((v, _)) = read((25 - shift) as nat, bytes.skip(at + 1)) {
        step(value as int, pow2(shift as nat) as int, (byte & 127) as int, v as int);
    }
}

pub fn u32(memory: &[u8], pos: u32, end: u32) -> (found: (u32, u32))
    requires
        end <= memory@.len(),
    ensures
        found.1 != 0 ==> pos < found.1 <= end && is_number(32, memory@.take(end as int).subrange(pos as int, found.1 as int), found.0 as nat),
        found.1 == 0 ==> found.0 == 0 && forall|stop: int, value: nat| pos <= stop <= end
            ==> !#[trigger] is_number(32, memory@.take(end as int).subrange(pos as int, stop), value),
{
    let mut m = Machine::enter(memory, &[pos, end], 2);
    let ghost bytes = memory@.take(end as int);
    let ghost value0 = 0u32;
    proof {
        powers();
        if pos <= end {
            numbers_from(bytes, pos as int);
            begins_at(bytes, pos as int);
        }
    }
    m.local_get(0);
    m.local_get(1);
    m.i32_ge_u();
    if m.pop() != 0 {
        proof {
            stops(bytes, pos as int, m.locals@[0] as int, value0, 0);
        }
        m.i32_const(0);
        m.i32_const(0);
        let r1 = m.pop();
        let r0 = m.pop();
        return (r0, r1);
    }
    m.local_get(0);
    m.i32_load8_u();
    m.local_set(3);
    m.local_get(0);
    m.i32_const(1);
    m.i32_add();
    m.local_set(0);
    proof {
        goes_on(bytes, pos as int, m.locals@[0] - 1, value0, 0, m.locals@[3]);
    }
    m.local_get(2);
    m.local_get(3);
    m.i32_const(127);
    m.i32_and();
    m.i32_const(0);
    m.i32_shl();
    m.i32_or();
    m.local_set(2);
    let ghost value1 = m.locals@[2];
    m.local_get(3);
    m.i32_const(128);
    m.i32_lt_u();
    if m.pop() != 0 {
        m.local_get(2);
        m.local_get(0);
        let r1 = m.pop();
        let r0 = m.pop();
        return (r0, r1);
    }
    m.local_get(0);
    m.local_get(1);
    m.i32_ge_u();
    if m.pop() != 0 {
        proof {
            stops(bytes, pos as int, m.locals@[0] as int, value1, 7);
        }
        m.i32_const(0);
        m.i32_const(0);
        let r1 = m.pop();
        let r0 = m.pop();
        return (r0, r1);
    }
    m.local_get(0);
    m.i32_load8_u();
    m.local_set(3);
    m.local_get(0);
    m.i32_const(1);
    m.i32_add();
    m.local_set(0);
    proof {
        goes_on(bytes, pos as int, m.locals@[0] - 1, value1, 7, m.locals@[3]);
    }
    m.local_get(2);
    m.local_get(3);
    m.i32_const(127);
    m.i32_and();
    m.i32_const(7);
    m.i32_shl();
    m.i32_or();
    m.local_set(2);
    let ghost value2 = m.locals@[2];
    m.local_get(3);
    m.i32_const(128);
    m.i32_lt_u();
    if m.pop() != 0 {
        m.local_get(2);
        m.local_get(0);
        let r1 = m.pop();
        let r0 = m.pop();
        return (r0, r1);
    }
    m.local_get(0);
    m.local_get(1);
    m.i32_ge_u();
    if m.pop() != 0 {
        proof {
            stops(bytes, pos as int, m.locals@[0] as int, value2, 14);
        }
        m.i32_const(0);
        m.i32_const(0);
        let r1 = m.pop();
        let r0 = m.pop();
        return (r0, r1);
    }
    m.local_get(0);
    m.i32_load8_u();
    m.local_set(3);
    m.local_get(0);
    m.i32_const(1);
    m.i32_add();
    m.local_set(0);
    proof {
        goes_on(bytes, pos as int, m.locals@[0] - 1, value2, 14, m.locals@[3]);
    }
    m.local_get(2);
    m.local_get(3);
    m.i32_const(127);
    m.i32_and();
    m.i32_const(14);
    m.i32_shl();
    m.i32_or();
    m.local_set(2);
    let ghost value3 = m.locals@[2];
    m.local_get(3);
    m.i32_const(128);
    m.i32_lt_u();
    if m.pop() != 0 {
        m.local_get(2);
        m.local_get(0);
        let r1 = m.pop();
        let r0 = m.pop();
        return (r0, r1);
    }
    m.local_get(0);
    m.local_get(1);
    m.i32_ge_u();
    if m.pop() != 0 {
        proof {
            stops(bytes, pos as int, m.locals@[0] as int, value3, 21);
        }
        m.i32_const(0);
        m.i32_const(0);
        let r1 = m.pop();
        let r0 = m.pop();
        return (r0, r1);
    }
    m.local_get(0);
    m.i32_load8_u();
    m.local_set(3);
    m.local_get(0);
    m.i32_const(1);
    m.i32_add();
    m.local_set(0);
    proof {
        goes_on(bytes, pos as int, m.locals@[0] - 1, value3, 21, m.locals@[3]);
    }
    m.local_get(2);
    m.local_get(3);
    m.i32_const(127);
    m.i32_and();
    m.i32_const(21);
    m.i32_shl();
    m.i32_or();
    m.local_set(2);
    let ghost value4 = m.locals@[2];
    m.local_get(3);
    m.i32_const(128);
    m.i32_lt_u();
    if m.pop() != 0 {
        m.local_get(2);
        m.local_get(0);
        let r1 = m.pop();
        let r0 = m.pop();
        return (r0, r1);
    }
    m.local_get(0);
    m.local_get(1);
    m.i32_ge_u();
    if m.pop() != 0 {
        proof {
            stops(bytes, pos as int, m.locals@[0] as int, value4, 28);
        }
        m.i32_const(0);
        m.i32_const(0);
        let r1 = m.pop();
        let r0 = m.pop();
        return (r0, r1);
    }
    m.local_get(0);
    m.i32_load8_u();
    m.local_set(3);
    m.local_get(0);
    m.i32_const(1);
    m.i32_add();
    m.local_set(0);
    m.local_get(3);
    m.i32_const(15);
    m.i32_gt_u();
    if m.pop() != 0 {
        proof {
            stops(bytes, pos as int, m.locals@[0] - 1, value4, 28);
        }
        m.i32_const(0);
        m.i32_const(0);
        let r1 = m.pop();
        let r0 = m.pop();
        return (r0, r1);
    }
    proof {
        goes_on(bytes, pos as int, m.locals@[0] - 1, value4, 28, m.locals@[3]);
    }
    m.local_get(2);
    m.local_get(3);
    m.i32_const(127);
    m.i32_and();
    m.i32_const(28);
    m.i32_shl();
    m.i32_or();
    m.local_set(2);
    m.local_get(2);
    m.local_get(0);
    let r1 = m.pop();
    let r0 = m.pop();
    return (r0, r1);
}

#[verifier::rlimit(60)]
pub fn sealed(memory: &[u8], len: u32) -> (found: u32)
    requires
        len <= memory@.len(),
    ensures
        found == 2 <==> crate::spec::sealed(memory@.take(len as int)),
        found == 1 <==> has_import_section(memory@.take(len as int)),
        found <= 2,
{
    let mut m = Machine::enter(memory, &[len], 4);
    let ghost bytes = memory@.take(len as int);
    proof {
        begins(bytes);
    }
    m.local_get(0);
    m.i32_const(8);
    m.i32_lt_u();
    if m.pop() != 0 {
        m.i32_const(0);
        let r0 = m.pop();
        return r0;
    }
    m.i32_const(0);
    m.i32_load();
    m.i32_const(1836278016);
    m.i32_ne();
    if m.pop() != 0 {
        m.i32_const(0);
        let r0 = m.pop();
        return r0;
    }
    m.i32_const(4);
    m.i32_load();
    m.i32_const(1);
    m.i32_ne();
    if m.pop() != 0 {
        m.i32_const(0);
        let r0 = m.pop();
        return r0;
    }
    proof {
        assert(bytes.take(8) =~= header());
        scan_decides(bytes);
    }
    m.i32_const(8);
    m.local_set(1);
    m.i32_const(2);
    m.local_set(4);
    m.empty();
    loop
        invariant
            len <= memory@.len(),
            bytes == memory@.take(len as int),
            m.memory == memory,
            m.stack@.len() == 0,
            m.locals@.len() == 5,
            m.locals@[0] == len,
            8 <= m.locals@[1] <= len,
            m.locals@[4] == 1 || m.locals@[4] == 2,
            crate::spec::sealed(bytes) <==> (scan(bytes.skip(8)) matches Some(ids) && !ids.contains(2)),
            has_import_section(bytes) <==> (scan(bytes.skip(8)) matches Some(ids) && ids.contains(2)),
            match scan(bytes.skip(m.locals@[1] as int)) {
                Some(rest) => scan(bytes.skip(8)) matches Some(ids)
                    && (ids.contains(2) <==> m.locals@[4] == 1 || rest.contains(2)),
                None => scan(bytes.skip(8)) is None,
            },
        ensures
            false,
        decreases len - m.locals@[1],
    {
        let ghost at = m.locals@[1] as int;
        m.local_get(1);
        m.local_get(0);
        m.i32_eq();
        if m.pop() != 0 {
            m.local_get(4);
            let r0 = m.pop();
            return r0;
        }
        m.local_get(1);
        m.i32_load8_u();
        proof {
            assert(bytes.skip(at).skip(1) =~= bytes.skip(at + 1));
            numbers_from(bytes, at + 1);
        }
        m.local_set(3);
        m.local_get(1);
        m.i32_const(1);
        m.i32_add();
        m.local_get(0);
        let a1 = m.pop();
        let a0 = m.pop();
        let (b0, b1) = u32(m.memory, a0, a1);
        m.push(b0);
        m.push(b1);
        m.local_set(1);
        m.local_set(2);
        m.local_get(1);
        m.i32_eqz();
        if m.pop() != 0 {
            m.i32_const(0);
            let r0 = m.pop();
            return r0;
        }
        m.local_get(2);
        m.local_get(0);
        m.local_get(1);
        m.i32_sub();
        m.i32_gt_u();
        if m.pop() != 0 {
            m.i32_const(0);
            let r0 = m.pop();
            return r0;
        }
        proof {
            let next = bytes.skip(m.locals@[1] + m.locals@[2]);
            assert(bytes.skip(at).skip(m.locals@[1] + m.locals@[2] - at) =~= next);
            if let Some(rest) = scan(next) {
                first_or_rest(memory@[at], rest);
            }
        }
        m.local_get(3);
        m.i32_const(2);
        m.i32_eq();
        if m.pop() != 0 {
            m.i32_const(1);
            m.local_set(4);
        }
        m.local_get(1);
        m.local_get(2);
        m.i32_add();
        m.local_set(1);
        m.empty(); continue;
    }
    m.unreachable();
}

/// How the bytes of any module begin.
proof fn begins(bytes: Seq<u8>)
    ensures
        forall|ids: Seq<u8>| #[trigger] framed(bytes, ids) ==> bytes.len() >= 8 && word(bytes, 0) == 0x6d736100 && word(bytes, 4) == 1,
{
    assert forall|ids: Seq<u8>| #[trigger] framed(bytes, ids) implies bytes.len() >= 8 && word(bytes, 0) == 0x6d736100 && word(bytes, 4) == 1 by {
        assert(forall|i: int| 0 <= i < 8 ==> bytes[i] == #[trigger] header()[i]);
    }
}

/// What `and` makes of two comparisons.
proof fn flags()
    ensures
        forall|a: bool, b: bool| #[trigger] (flag(a) & flag(b)) == flag(a && b),
{
    assert(1u32 & 1 == 1 && 1u32 & 0 == 0 && 0u32 & 1 == 0 && 0u32 & 0 == 0) by (bit_vector);
}

/// The seven low bits of a byte, and the one above them.
proof fn low_bits(byte: u32)
    requires
        byte < 256,
    ensures
        byte & 128 == 0 <==> byte < 128,
        byte & 127 == if byte < 128 { byte as int } else { byte - 128 },
{
    assert(byte < 256 ==> (byte & 128 == 0 <==> byte < 128)) by (bit_vector);
    assert(byte < 128 ==> byte & 127 == byte) by (bit_vector);
    assert(byte < 256 && byte >= 128 ==> byte & 127 == byte - 128) by (bit_vector);
}

} // verus!
