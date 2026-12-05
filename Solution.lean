module

public import Mathlib
public import OeisA394429.Proof

/-!
# The question in OEIS A394429: cycles of lengths 7 to 12

OEIS A394429 (https://oeis.org/A394429, by Nicolas Bělohoubek, Aug 17 2026) has the name

> Numbers which are the minimum of a cycle in the map x -> A257850(x) + A257297(x).

where A257850(x) = floor(x/10) * (x mod 10) and A257297(x) = (initial digit of x) * (x with
initial digit removed), in base 10. For example F(268) = 2*68 + 26*8 = 344 and
F(344) = 3*44 + 34*4 = 268, so 268 and 344 form a cycle of length 2. A comment of the entry
(unsigned; by the author) says:

> There are infinitely many m-cycles for m < 7. For a proof of the existence of 1-cycles, see
> A368062. The existence of 2-cycles through 6-cycles is proved by construction, see links. Are
> there any longer cycles?

The theorem `OeisA394429.lengths7To12` answers yes for the lengths 7, 8, 9, 10, 11 and 12: for
each of these m and every bound B there is an integer x > B that lies on a cycle of exact
length m. So there are infinitely many cycles of each of these six lengths. Nothing is stated
here about lengths 13 and above.

This file is `Challenge.lean` with the proof filled in. The proof is `A394429.exactPeriod7`, ...,
`A394429.exactPeriod12` of the module `OeisA394429.Proof`, which are stated for definitions with
the same bodies in the namespace `A394429`.
-/

@[expose] public section

namespace OeisA394429

/-- The map of the name line of A394429, "x -> A257850(x) + A257297(x)", in base 10:
A257297(x) = (initial digit of x) * (x with initial digit removed) and
A257850(x) = floor(x/10) * (x mod 10). For x >= 1, `place` is the power of 10 at the initial
digit of x, `x / place` is the initial digit and `x % place` is x with the initial digit
removed. For example `decimalMap 268 = 2 * 68 + 8 * 26 = 344`. -/
def decimalMap (x : ℕ) : ℕ :=
  let place := 10 ^ Nat.log 10 x
  (x / place) * (x % place) + (x % 10) * (x / 10)

/-- `x` returns to itself after exactly `m` steps of the map, and not before: x lies on a cycle
of exact length m. -/
def FirstReturn (x m : ℕ) : Prop :=
  0 < m ∧ decimalMap^[m] x = x ∧ ∀ i, 0 < i → i < m → decimalMap^[i] x ≠ x

/-- Above every bound there is an integer on a cycle of exact length `m`. -/
def ArbitrarilyLargeStarts (m : ℕ) : Prop := ∀ B, ∃ x, B < x ∧ FirstReturn x m

/-- **Answer, for the lengths 7 to 12, to the question in OEIS A394429** ("There are infinitely
many m-cycles for m < 7. [...] Are there any longer cycles?"): for each m = 7, 8, 9, 10, 11, 12
and every bound B there is an integer x > B lying on a cycle of exact length m of the map
x -> A257850(x) + A257297(x); hence there are infinitely many cycles of each of these lengths.
Nothing is stated for m >= 13. -/
theorem lengths7To12 :
    ArbitrarilyLargeStarts 7 ∧ ArbitrarilyLargeStarts 8 ∧ ArbitrarilyLargeStarts 9 ∧
      ArbitrarilyLargeStarts 10 ∧ ArbitrarilyLargeStarts 11 ∧ ArbitrarilyLargeStarts 12 := by
  exact ⟨A394429.exactPeriod7, A394429.exactPeriod8, A394429.exactPeriod9,
    A394429.exactPeriod10, A394429.exactPeriod11, A394429.exactPeriod12⟩

end OeisA394429
