-------------------------------- MODULE Seal --------------------------------
(* The design of $sealed and $u32 in wasm/watertight.wat, after the header.  *)
(* TLC tries it on every string of at most MaxLen bytes, with small bytes    *)
(* and a small word, so that arithmetic wraps around within reach.           *)
EXTENDS Naturals, Sequences

CONSTANTS
  Base,      \* a byte of Base or more says that another one follows: 128 in WebAssembly
  Groups,    \* the most bytes a number has: 5
  Last,      \* the byte in the last place is below this: 16
  Word,      \* arithmetic wraps around at this: 2^32
  Import,    \* the id of the import section: 2
  MaxLen,    \* the longest string tried, below Word
  Naive      \* TRUE checks a size with an addition that can wrap around

Byte == 0 .. 2 * Base - 1
Add(a, b) == (a + b) % Word

VARIABLES bytes, pc, pos, value, group, id, verdict
vars == <<bytes, pc, pos, value, group, id, verdict>>

Len0 == Len(bytes)
At(p) == bytes[p + 1]

-----------------------------------------------------------------------------
(* What the answer should be, in plain numbers that never wrap around.       *)

RECURSIVE Value(_, _)
Value(p, k) == IF k = 0 THEN 0 ELSE (At(p) % Base) + Base * Value(p + 1, k - 1)

\* The numbers of k bytes that start at p. There is at most one k for each p.
Lengths(p) ==
  { k \in 1 .. Groups :
      /\ p + k <= Len0
      /\ \A i \in 0 .. k - 2 : At(p + i) >= Base
      /\ At(p + k - 1) < Base
      /\ k = Groups => At(p + k - 1) < Last }

RECURSIVE Answer(_)
Answer(p) ==
  IF p = Len0 THEN 2
  ELSE IF Lengths(p + 1) = {} THEN 0
  ELSE LET k == CHOOSE k \in Lengths(p + 1) : TRUE
           next == p + 1 + k + Value(p + 1, k)
       IN IF next > Len0 THEN 0
          ELSE LET rest == Answer(next)
               IN IF rest = 0 THEN 0 ELSE IF At(p) = Import THEN 1 ELSE rest

-----------------------------------------------------------------------------
(* What the program does, one action for each turn of a loop.                *)

Init ==
  /\ bytes \in UNION { [1 .. n -> Byte] : n \in 0 .. MaxLen }
  /\ pc = "section" /\ pos = 0 /\ value = 0 /\ group = 0 /\ id = 0 /\ verdict = 2

Stop(answer) == pc' = "done" /\ verdict' = answer /\ UNCHANGED <<bytes, pos, value, group, id>>

Section ==
  /\ pc = "section"
  /\ IF pos = Len0 THEN Stop(verdict)
     ELSE /\ id' = At(pos) /\ pos' = Add(pos, 1) /\ value' = 0 /\ group' = 0
          /\ pc' = "number" /\ UNCHANGED <<bytes, verdict>>

Number ==
  /\ pc = "number"
  /\ IF pos >= Len0 \/ (group = Groups - 1 /\ At(pos) >= Last) THEN Stop(0)
     ELSE /\ value' = value + (At(pos) % Base) * Base ^ group
          /\ group' = group + 1
          /\ pc' = IF At(pos) >= Base THEN "number" ELSE "skip"
          /\ pos' = Add(pos, 1)
          /\ UNCHANGED <<bytes, id, verdict>>

TooLong == IF Naive THEN Add(pos, value) > Len0 ELSE value > Len0 - pos

Skip ==
  /\ pc = "skip"
  /\ IF TooLong THEN Stop(0)
     ELSE /\ pos' = Add(pos, value)
          /\ verdict' = IF id = Import THEN 1 ELSE verdict
          /\ pc' = "section" /\ UNCHANGED <<bytes, value, group, id>>

Next == Section \/ Number \/ Skip
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

-----------------------------------------------------------------------------
Fits == value < Word /\ group <= Groups
InBounds == pos <= Len0
Correct == pc = "done" => verdict = Answer(0)
Ends == <>(pc = "done")
\* A finished run stays where it is, so TLC's deadlock check is off.
=============================================================================
