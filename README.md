# The question in OEIS A394429: cycles of lengths 7 to 12

Lean 4 / Mathlib proof that the map of [A394429](https://oeis.org/A394429) has infinitely many
cycles of each exact length 7, 8, 9, 10, 11 and 12.

The map is F(x) = A257850(x) + A257297(x) = floor(x/10) * (x mod 10) + (initial digit of x) *
(x with its initial digit removed), in base 10; for example F(268) = 344 and F(344) = 268.
A394429 (by Nicolas Bělohoubek, Aug 17 2026) lists the minima of the cycles of F. The entry says
"There are infinitely many m-cycles for m < 7. [...] Are there any longer cycles?". The theorem
`OeisA394429.lengths7To12` says: for each m = 7, ..., 12 and every bound B there is an integer
x > B with F^m(x) = x and F^i(x) != x for 0 < i < m.

Nothing is proved about lengths 13 and above. The proof checks explicit families of starting
values with `decide +kernel` (kernel computation); it does not use `native_decide`.

## Files

- `Challenge.lean`: the definitions and the statement, with `sorry` in place of the proof. Imports only Mathlib.
- `Solution.lean`: the same text with the proof, which uses `OeisA394429/Proof.lean`.
- `OeisA394429/Proof.lean`: the proof, ported to Lean's module system from `lean-verified/Proofs/A394429.lean` of
  [QuantQJ/oeis-proofs](https://github.com/QuantQJ/oeis-proofs/tree/480dcbe0bea4445db630804f579a7ce58700ba2e/lean-verified) with no change to statements or proofs
  (`PORTING.md`).
- `Statements.lean`: the claim as a `Prop`, importing only Mathlib, with no proofs.
- `Verify.lean`: proves the `Prop` of `Statements.lean` from the proof and from `Solution.lean`, and prints the axioms.
- `comparator.json`, `formalization.yaml`: Palomar registry metadata. `formalization.yaml` lists the
  differences between the Lean statement and the wording of the OEIS entry (`fidelity.divergences`).
- `verification/`: record of the local build and checks.

## Building

Lean 4.35.0 (`lean-toolchain`), Mathlib v4.35.0 (`lake-manifest.json`, revision
56a005855ea17e0b0958f73ec801ae140b0a1679); no other dependency.

    lake exe cache get
    lake build

Axioms of `OeisA394429.lengths7To12`: `propext`, `Classical.choice`, `Quot.sound`.

## How this was made

The Lean proof was written by AI coding agents directed by the author, James Campbell Ross Stuart Kerr, and compiled
locally. It has not been reviewed by a third party, and no written proof of the statement is an
approved comment of the OEIS entry.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/palomar-oeis-a394429/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## Licence

Apache-2.0 (`LICENSE`).
