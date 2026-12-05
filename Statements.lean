module

public import Mathlib

/-!
# Statements

The claim of this repository, isolated from its proof. This file imports only Mathlib and contains
no proofs. `Verify.lean` proves `Statements.A394429.Lengths7To12` from the proof module and from
`Solution.lean`, and prints the axioms used.

"Entry" means the page https://oeis.org/A394429 as read on 2026-12-05.
-/

@[expose] public section

namespace Statements

namespace A394429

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

/-- Comment of A394429: "There are infinitely many m-cycles for m < 7. [...] Are there
any longer cycles?"  Answer for the lengths 7 to 12 only: for each m = 7, 8, 9, 10, 11, 12 and
every bound B there is an integer x > B lying on a cycle of exact length m (hence infinitely many
such cycles).  Nothing is stated for m >= 13. Source: https://oeis.org/A394429, comments
section. -/
def Lengths7To12 : Prop :=
  ArbitrarilyLargeStarts 7 ∧ ArbitrarilyLargeStarts 8 ∧ ArbitrarilyLargeStarts 9 ∧
    ArbitrarilyLargeStarts 10 ∧ ArbitrarilyLargeStarts 11 ∧ ArbitrarilyLargeStarts 12

end A394429

end Statements
