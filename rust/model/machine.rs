//! What each WebAssembly instruction does that wasm/watertight.wat uses, and no other.
//! Any program made of these instructions could be proven on it.
use vstd::prelude::*;

verus! {

/// One function that runs: its stack, with the top at the end, its locals, and the memory, which no instruction here writes.
pub struct Machine<'a> {
    pub stack: Vec<u32>,
    pub locals: Vec<u32>,
    pub memory: &'a [u8],
}

pub open spec fn flag(holds: bool) -> u32 {
    if holds { 1 } else { 0 }
}

impl<'a> Machine<'a> {
    pub open spec fn top(&self, depth: int) -> u32 {
        self.stack@[self.stack@.len() - 1 - depth]
    }

    /// Nothing but the stack changed: `taken` values left it and `value` came on top.
    pub open spec fn gives(&self, before: Self, taken: int, value: u32) -> bool {
        &&& self.locals@ == before.locals@
        &&& self.memory == before.memory
        &&& self.stack@ == before.stack@.take(before.stack@.len() - taken).push(value)
    }

    /// A call: the arguments are the first locals, and the others are 0.
    pub fn enter(memory: &'a [u8], arguments: &[u32], others: usize) -> (m: Self)
        requires
            arguments@.len() + others <= 100,
        ensures
            m.memory == memory,
            m.stack@.len() == 0,
            m.locals@ == arguments@ + Seq::new(others as nat, |i: int| 0u32),
    {
        let mut locals: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < arguments.len() + others
            invariant
                arguments@.len() + others <= 100,
                i <= arguments@.len() + others,
                locals@ =~= (arguments@ + Seq::new(others as nat, |i: int| 0u32)).take(i as int),
            decreases arguments@.len() + others - i,
        {
            locals.push(if i < arguments.len() { arguments[i] } else { 0 });
            i += 1;
        }
        Machine { stack: Vec::new(), locals, memory }
    }

    pub fn push(&mut self, value: u32)
        ensures
            final(self).gives(*old(self), 0, value),
    {
        self.stack.push(value);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() as int).push(value));
    }

    pub fn pop(&mut self) -> (value: u32)
        requires
            old(self).stack@.len() > 0,
        ensures
            value == old(self).top(0),
            final(self).stack@ == old(self).stack@.drop_last(),
            final(self).locals@ == old(self).locals@,
            final(self).memory == old(self).memory,
    {
        self.stack.pop().unwrap()
    }

    pub fn local_get(&mut self, i: usize)
        requires
            i < old(self).locals@.len(),
        ensures
            final(self).gives(*old(self), 0, old(self).locals@[i as int]),
    {
        let value = self.locals[i];
        self.push(value);
    }

    pub fn local_set(&mut self, i: usize)
        requires
            i < old(self).locals@.len(),
            old(self).stack@.len() > 0,
        ensures
            final(self).stack@ == old(self).stack@.drop_last(),
            final(self).locals@ == old(self).locals@.update(i as int, old(self).top(0)),
            final(self).memory == old(self).memory,
    {
        let value = self.pop();
        self.locals.set(i, value);
    }

    pub fn i32_const(&mut self, value: u32)
        ensures
            final(self).gives(*old(self), 0, value),
    {
        self.push(value);
    }

    /// Takes the two operands off the stack, the first one deeper.
    fn two(&mut self) -> (r: (u32, u32))
        requires
            old(self).stack@.len() > 1,
        ensures
            r == (old(self).top(1), old(self).top(0)),
            final(self).stack@ == old(self).stack@.take(old(self).stack@.len() - 2),
            final(self).locals@ == old(self).locals@,
            final(self).memory == old(self).memory,
    {
        let b = self.pop();
        let a = self.pop();
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2));
        (a, b)
    }

    fn answer(&mut self, holds: bool)
        ensures
            final(self).gives(*old(self), 0, flag(holds)),
    {
        self.push(if holds { 1 } else { 0 });
    }

    pub fn i32_ge_u(&mut self)
        requires
            old(self).stack@.len() > 1,
        ensures
            final(self).gives(*old(self), 2, flag(old(self).top(1) >= old(self).top(0))),
    {
        let (a, b) = self.two();
        self.answer(a >= b);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2).push(self.top(0)));
    }

    pub fn i32_gt_u(&mut self)
        requires
            old(self).stack@.len() > 1,
        ensures
            final(self).gives(*old(self), 2, flag(old(self).top(1) > old(self).top(0))),
    {
        let (a, b) = self.two();
        self.answer(a > b);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2).push(self.top(0)));
    }

    pub fn i32_lt_u(&mut self)
        requires
            old(self).stack@.len() > 1,
        ensures
            final(self).gives(*old(self), 2, flag(old(self).top(1) < old(self).top(0))),
    {
        let (a, b) = self.two();
        self.answer(a < b);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2).push(self.top(0)));
    }

    pub fn i32_eq(&mut self)
        requires
            old(self).stack@.len() > 1,
        ensures
            final(self).gives(*old(self), 2, flag(old(self).top(1) == old(self).top(0))),
    {
        let (a, b) = self.two();
        self.answer(a == b);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2).push(self.top(0)));
    }

    pub fn i32_ne(&mut self)
        requires
            old(self).stack@.len() > 1,
        ensures
            final(self).gives(*old(self), 2, flag(old(self).top(1) != old(self).top(0))),
    {
        let (a, b) = self.two();
        self.answer(a != b);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2).push(self.top(0)));
    }

    pub fn i32_and(&mut self)
        requires
            old(self).stack@.len() > 1,
        ensures
            final(self).gives(*old(self), 2, old(self).top(1) & old(self).top(0)),
    {
        let (a, b) = self.two();
        self.push(a & b);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2).push(self.top(0)));
    }

    pub fn i32_or(&mut self)
        requires
            old(self).stack@.len() > 1,
        ensures
            final(self).gives(*old(self), 2, old(self).top(1) | old(self).top(0)),
    {
        let (a, b) = self.two();
        self.push(a | b);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2).push(self.top(0)));
    }

    pub fn i32_shl(&mut self)
        requires
            old(self).stack@.len() > 1,
        ensures
            final(self).gives(*old(self), 2, old(self).top(1) << (old(self).top(0) % 32)),
    {
        let (a, b) = self.two();
        self.push(a << (b % 32));
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2).push(self.top(0)));
    }

    pub fn i32_add(&mut self)
        requires
            old(self).stack@.len() > 1,
        ensures
            final(self).gives(*old(self), 2, ((old(self).top(1) + old(self).top(0)) % 0x1_0000_0000) as u32),
    {
        let (a, b) = self.two();
        self.push(((a as u64 + b as u64) % 0x1_0000_0000) as u32);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2).push(self.top(0)));
    }

    pub fn i32_sub(&mut self)
        requires
            old(self).stack@.len() > 1,
        ensures
            final(self).gives(*old(self), 2, ((old(self).top(1) - old(self).top(0)) % 0x1_0000_0000) as u32),
    {
        let (a, b) = self.two();
        self.push(((0x1_0000_0000 + a as u64 - b as u64) % 0x1_0000_0000) as u32);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 2).push(self.top(0)));
    }

    pub fn i32_eqz(&mut self)
        requires
            old(self).stack@.len() > 0,
        ensures
            final(self).gives(*old(self), 1, flag(old(self).top(0) == 0)),
    {
        let a = self.pop();
        self.answer(a == 0);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 1).push(flag(a == 0)));
    }

    /// A load past the end of the memory traps, so the proof has to show that none happens.
    pub fn i32_load8_u(&mut self)
        requires
            old(self).stack@.len() > 0,
            old(self).top(0) < old(self).memory@.len(),
        ensures
            final(self).gives(*old(self), 1, old(self).memory@[old(self).top(0) as int] as u32),
    {
        let at = self.pop() as usize;
        self.push(self.memory[at] as u32);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 1).push(self.memory@[at as int] as u32));
    }

    /// Four bytes, the lowest first.
    pub fn i32_load(&mut self)
        requires
            old(self).stack@.len() > 0,
            old(self).top(0) + 4 <= old(self).memory@.len(),
        ensures
            final(self).gives(*old(self), 1, word(old(self).memory@, old(self).top(0) as int)),
    {
        let at = self.pop() as usize;
        let m = self.memory;
        let value = m[at] as u32 + 0x100 * m[at + 1] as u32 + 0x1_0000 * m[at + 2] as u32 + 0x100_0000 * m[at + 3] as u32;
        self.push(value);
        assert(self.stack@ =~= old(self).stack@.take(old(self).stack@.len() - 1).push(value));
    }

    /// Stands where a loop starts or goes on, and the proof has to show that the stack is empty there.
    pub fn empty(&self)
        requires
            self.stack@.len() == 0,
    {
    }

    /// Reaching this instruction traps, so the proof has to show that nothing does.
    pub fn unreachable(&self) -> !
        requires
            false,
    {
        loop
            invariant
                false,
            decreases 0int,
        {
        }
    }
}

pub open spec fn word(m: Seq<u8>, at: int) -> u32 {
    (m[at] + 0x100 * m[at + 1] + 0x1_0000 * m[at + 2] + 0x100_0000 * m[at + 3]) as u32
}

} // verus!
