module

public import Statements
public import Solution
public import OeisA394429.Proof

/-!
# Verify

Proves the statement of `Statements.lean` from the proof module and from `Solution.lean`, proves
that the definitions of `Statements.lean` agree with the copies used there, and prints the axioms.
-/

@[expose] public section

namespace Verify

/-! ## Bridges: `Statements` and the proof module (namespace `A394429`) -/

theorem decimalMap_eq : Statements.A394429.decimalMap = A394429.decimalMap := rfl

theorem firstReturn_eq : Statements.A394429.FirstReturn = A394429.FirstReturn := rfl

theorem arbitrarilyLargeStarts_eq :
    Statements.A394429.ArbitrarilyLargeStarts = A394429.ArbitrarilyLargeStarts := rfl

/-! ## Bridges: `Statements` and `Solution` (namespace `OeisA394429`) -/

theorem solution_decimalMap_eq : Statements.A394429.decimalMap = OeisA394429.decimalMap := rfl

theorem solution_firstReturn_eq : Statements.A394429.FirstReturn = OeisA394429.FirstReturn := rfl

theorem solution_arbitrarilyLargeStarts_eq :
    Statements.A394429.ArbitrarilyLargeStarts = OeisA394429.ArbitrarilyLargeStarts := rfl

/-! ## The example of the entry -/

theorem decimalMap_268 : Statements.A394429.decimalMap 268 = 344 := by decide

theorem decimalMap_344 : Statements.A394429.decimalMap 344 = 268 := by decide

/-! ## The statement -/

theorem A394429_lengths7To12 : Statements.A394429.Lengths7To12 :=
  ⟨A394429.exactPeriod7, A394429.exactPeriod8, A394429.exactPeriod9, A394429.exactPeriod10,
    A394429.exactPeriod11, A394429.exactPeriod12⟩

/-- The theorem of `Solution.lean` has the type recorded in `Statements.lean`. -/
theorem solution_lengths7To12 : Statements.A394429.Lengths7To12 :=
  OeisA394429.lengths7To12

end Verify

#print axioms Verify.A394429_lengths7To12
#print axioms Verify.solution_lengths7To12
#print axioms OeisA394429.lengths7To12
