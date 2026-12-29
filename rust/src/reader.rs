//! The same answers as in spec.rs, as functions that read from the front. Verus checks that both agree.
use crate::spec::*;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The number at the front of the bytes, and how many bytes it takes.
pub open spec fn read(n: nat, s: Seq<u8>) -> Option<(nat, nat)>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0] < 128 {
        if s[0] < pow2(n) { Some((s[0] as nat, 1)) } else { None }
    } else if n <= 7 {
        None
    } else {
        match read((n - 7) as nat, s.skip(1)) {
            Some((m, k)) => Some(((128 * m + (s[0] - 128)) as nat, k + 1)),
            None => None,
        }
    }
}

/// The ids of the sections that the bytes are.
pub open spec fn scan(s: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(Seq::empty())
    } else {
        match read(32, s.skip(1)) {
            Some((size, k)) if 1 + k + size <= s.len() => match scan(s.skip((1 + k + size) as int)) {
                Some(ids) => Some(seq![s[0]] + ids),
                None => None,
            },
            _ => None,
        }
    }
}

pub proof fn read_fits(n: nat, s: Seq<u8>)
    ensures
        read(n, s) matches Some((_, k)) ==> 0 < k <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 && s[0] >= 128 && n > 7 {
        read_fits((n - 7) as nat, s.skip(1));
    }
}

pub proof fn read_is_number(n: nat, s: Seq<u8>, k: int, value: nat)
    requires
        0 <= k <= s.len(),
    ensures
        is_number(n, s.take(k), value) <==> read(n, s) == Some((value, k as nat)),
    decreases s.len(),
{
    read_fits(n, s);
    if k > 0 {
        assert(s.take(k)[0] == s[0]);
        if s[0] >= 128 && n > 7 {
            let rest = s.skip(1);
            let low = (n - 7) as nat;
            assert(s.take(k).skip(1) =~= rest.take(k - 1));
            if is_number(n, s.take(k), value) {
                let m = choose|m: nat| value == #[trigger] before(s[0], m) && is_number(low, s.take(k).skip(1), m);
                read_is_number(low, rest, k - 1, m);
            }
            if read(n, s) == Some((value, k as nat)) {
                let m = read(low, rest).unwrap().0;
                read_is_number(low, rest, k - 1, m);
                assert(value == before(s.take(k)[0], m) && is_number(low, s.take(k).skip(1), m));
            }
        }
    }
}

/// The same for the bytes from `start` on.
pub proof fn numbers_from(s: Seq<u8>, start: int)
    requires
        0 <= start <= s.len(),
    ensures
        forall|end: int, value: nat| start <= end <= s.len() ==> (#[trigger] is_number(32, s.subrange(start, end), value)
            <==> read(32, s.skip(start)) == Some((value, (end - start) as nat))),
        read(32, s.skip(start)) matches Some((value, k)) ==> 0 < k <= s.len() - start
            && is_number(32, s.subrange(start, start + k), value),
{
    assert forall|end: int, value: nat| start <= end <= s.len() implies (#[trigger] is_number(32, s.subrange(start, end), value)
        <==> read(32, s.skip(start)) == Some((value, (end - start) as nat))) by {
        assert(s.skip(start).take(end - start) =~= s.subrange(start, end));
        read_is_number(32, s.skip(start), end - start, value);
    }
    read_fits(32, s.skip(start));
}

/// One more byte read is seven more bits.
pub proof fn step(value: int, power: int, bits: int, m: int)
    ensures
        value + power * (128 * m + bits) == (value + power * bits) + (128 * power) * m,
{
    assert(value + power * (128 * m + bits) == (value + power * bits) + (128 * power) * m) by (nonlinear_arith);
}

pub proof fn first_or_rest(id: u8, rest: Seq<u8>)
    ensures
        (seq![id] + rest).contains(2) <==> id == 2 || rest.contains(2),
{
    let all = seq![id] + rest;
    assert(all[0] == id);
    if rest.contains(2) {
        let i = choose|i: int| 0 <= i < rest.len() && rest[i] == 2;
        assert(all[i + 1] == 2);
    }
    if all.contains(2) && id != 2 {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == 2;
        assert(rest[i - 1] == 2);
    }
}

pub proof fn scan_is_sections(s: Seq<u8>, ids: Seq<u8>)
    ensures
        are_sections(s, ids) <==> scan(s) == Some(ids),
    decreases s.len(),
{
    if s.len() > 0 {
        if are_sections(s, ids) {
            let (size, content, rest) = choose|size: Seq<u8>, content: Seq<u8>, rest: Seq<u8>|
                s == seq![ids[0]] + size + content + rest && #[trigger] is_section(size, content, rest)
                    && are_sections(rest, ids.skip(1));
            assert(s.skip(1).take(size.len() as int) =~= size);
            read_is_number(32, s.skip(1), size.len() as int, content.len());
            assert(s.skip((1 + size.len() + content.len()) as int) =~= rest);
            scan_is_sections(rest, ids.skip(1));
            assert(seq![ids[0]] + ids.skip(1) =~= ids);
        }
        if scan(s) == Some(ids) {
            let (v, k) = read(32, s.skip(1)).unwrap();
            read_fits(32, s.skip(1));
            let size = s.skip(1).take(k as int);
            let content = s.subrange(1 + k as int, (1 + k + v) as int);
            let rest = s.skip((1 + k + v) as int);
            read_is_number(32, s.skip(1), k as int, v);
            assert(is_section(size, content, rest));
            assert(ids.skip(1) =~= scan(rest).unwrap());
            scan_is_sections(rest, ids.skip(1));
            assert(s =~= seq![ids[0]] + size + content + rest);
        }
    } else if are_sections(s, ids) {
        assert(ids =~= Seq::<u8>::empty());
    }
}

/// What a whole module comes to, once the ids of its sections are known.
pub proof fn scan_decides(s: Seq<u8>)
    requires
        s.len() >= 8,
        s.take(8) == header(),
    ensures
        sealed(s) <==> (scan(s.skip(8)) matches Some(ids) && !ids.contains(2)),
        has_import_section(s) <==> (scan(s.skip(8)) matches Some(ids) && ids.contains(2)),
{
    assert(s =~= header() + s.skip(8));
    assert forall|ids: Seq<u8>| #[trigger] framed(s, ids) <==> scan(s.skip(8)) == Some(ids) by {
        scan_is_sections(s.skip(8), ids);
        assert forall|t: Seq<u8>| s == header() + t implies #[trigger] are_sections(t, ids) == are_sections(s.skip(8), ids) by {
            assert(t =~= s.skip(8));
        }
    }
    if let Some(ids) = scan(s.skip(8)) {
        assert(framed(s, ids));
    }
}

/// Seven more bits land above the ones already read.
pub proof fn or_adds(value: u32, bits: u32, shift: u32)
    requires
        shift == 0 || shift == 7 || shift == 14 || shift == 21 || shift == 28,
        value < pow2(shift as nat),
        bits < 128,
        shift == 28 ==> bits < 16,
    ensures
        value | (bits << shift) == value + pow2(shift as nat) * bits,
        shift < 28 ==> value + pow2(shift as nat) * bits < pow2((shift + 7) as nat),
{
    powers();
    if shift == 0 {
        assert(value == 0 && bits < 128 ==> value | (bits << 0) == bits) by (bit_vector);
    } else if shift == 7 {
        assert(value < 0x80 && bits < 128 ==> value | (bits << 7) == value + 0x80 * bits) by (bit_vector);
    } else if shift == 14 {
        assert(value < 0x4000 && bits < 128 ==> value | (bits << 14) == value + 0x4000 * bits) by (bit_vector);
    } else if shift == 21 {
        assert(value < 0x20_0000 && bits < 128 ==> value | (bits << 21) == value + 0x20_0000 * bits) by (bit_vector);
    } else {
        assert(value < 0x1000_0000 && bits < 16 ==> value | (bits << 28) == value + 0x1000_0000 * bits) by (bit_vector);
    }
}

pub proof fn powers()
    ensures
        pow2(0) == 1,
        pow2(4) == 16,
        pow2(7) == 0x80,
        pow2(11) == 0x800,
        pow2(14) == 0x4000,
        pow2(18) == 0x4_0000,
        pow2(21) == 0x20_0000,
        pow2(25) == 0x200_0000,
        pow2(28) == 0x1000_0000,
        pow2(32) == 0x1_0000_0000,
{
    vstd::arithmetic::power2::lemma2_to64();
}

} // verus!
