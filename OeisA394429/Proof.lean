/-
OEIS A394429: "Numbers which are the minimum of a cycle in the map
x -> A257850(x) + A257297(x)", i.e. x -> (first digit)*(x with its first digit deleted)
+ (last digit)*(x with its last digit deleted), in base 10.

Statement: for each m = 7, 8, 9, 10, 11, 12 and every bound B there is an integer x > B whose
first return under the map happens after exactly m steps (so there are infinitely many cycles
of exact length m).

Method (that of the single-8 certificates, for general last-digit words): every orbit point
has first digit 1 and is an affine function p + q*t of t, where 10^e = R + 10*D*t; the
coefficient tests are decided by the kernel, and 10^e mod 10*D is evaluated by binary
exponentiation.

Lean 4.35.0, Mathlib 56a005855ea1
-/
module

public import Mathlib

@[expose] public section

namespace A394429

/-- Multiply each end digit by the number left after deleting that digit, then add. -/
def decimalMap (x : ℕ) : ℕ :=
  let place := 10 ^ Nat.log 10 x
  (x / place) * (x % place) + (x % 10) * (x / 10)

/-- `x` returns to itself after exactly `m` steps, and not before. -/
def FirstReturn (x m : ℕ) : Prop :=
  0 < m ∧ decimalMap^[m] x = x ∧ ∀ i, 0 < i → i < m → decimalMap^[i] x ≠ x

/-- Above every bound there is a starting integer of the asserted least period. -/
def ArbitrarilyLargeStarts (m : ℕ) := ∀ B, ∃ x, B < x ∧ FirstReturn x m

def residue (m : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: ds => (10 ^ d * residue m ds ^ 2) % m

theorem residue_spec (m : ℕ) (ds : List ℕ) :
    residue m ds ≡ 10 ^ (Nat.ofDigits 2 ds) [MOD m] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [Nat.ofDigits_cons, pow_add, Nat.mul_comm 2 _, pow_mul]
    exact (Nat.mod_modEq _ m).trans ((ih.pow 2).mul_left _)

theorem binary_remainder (m e r : ℕ)
    (h : residue m (Nat.digits 2 e) % m = r) : 10 ^ e % m = r := by
  have hs := residue_spec m (Nat.digits 2 e)
  rw [Nat.ofDigits_digits] at hs
  exact Eq.trans (Eq.symm hs) h

abbrev Line := ℕ × ℕ

def val (p : Line) (t : ℕ) := p.1 + p.2 * t

/-- Coefficient tests: digit bounds and the exact affine step. -/
def stepTest (s x y : Line) (b : ℕ) : Prop :=
  s.1 ≤ x.1 ∧ s.2 ≤ x.2 ∧ x.1 < 2 * s.1 ∧ x.2 ≤ 2 * s.2 ∧
  x.1 % 10 = b ∧ x.2 % 10 = 0 ∧
  (10 + b) * x.1 = 10 * y.1 + 10 * s.1 + b * b ∧
  (10 + b) * x.2 = 10 * y.2 + 10 * s.2

instance (s x y : Line) (b : ℕ) : Decidable (stepTest s x y b) := by
  unfold stepTest
  infer_instance

theorem step_sound {s x y : Line} {e t b : ℕ}
    (hs : val s t = 10 ^ e) (h : stepTest s x y b) :
    decimalMap (val x t) = val y t ∧ val x t % 10 = b := by
  obtain ⟨l₀, l₁, h₀, h₁, b₀, b₁, c₀, c₁⟩ := h
  have lo : val s t ≤ val x t := Nat.add_le_add l₀ (Nat.mul_le_mul_right t l₁)
  have hi : val x t < 2 * val s t := by
    unfold val
    nlinarith only [h₀, Nat.mul_le_mul_right t h₁]
  have last : val x t % 10 = b := by
    unfold val
    rw [Nat.add_mod, Nat.mul_mod, b₁, zero_mul]
    simpa using b₀
  refine ⟨?_, last⟩
  have lg : Nat.log 10 (val x t) = e := by
    apply Nat.log_eq_of_pow_le_of_lt_pow (hs ▸ lo)
    rw [pow_succ, ← hs]
    omega
  have lead : val x t / val s t = 1 := by
    have pos : 0 < val s t := by rw [hs]; positivity
    exact (Nat.div_eq_iff pos).2 (by constructor <;> omega)
  have rem : val x t % val s t = val x t - val s t := by
    have hh := Nat.mod_add_div (val x t) (val s t)
    rw [lead, Nat.mul_one] at hh
    omega
  have affine : (10 + b) * val x t = 10 * val y t + 10 * val s t + b * b := by
    unfold val
    nlinarith only [c₀, congrArg (· * t) c₁]
  have decomp := Nat.mod_add_div (val x t) 10
  rw [last] at decomp
  unfold decimalMap
  dsimp only
  rw [lg, ← hs, lead, rem, last, one_mul]
  have sub := Nat.sub_add_cancel lo
  nlinarith only [affine, congrArg (b * ·) decomp, sub]

/-- A closed walk of `m` certified steps whose last-digit word is fixed by no nontrivial
rotation is a first return after exactly `m` steps. -/
theorem orbit_sound {m e t : ℕ} {s : Line} {row : ℕ → Line} {dig : ℕ → ℕ}
    (hm : 0 < m) (hs : val s t = 10 ^ e) (hrow : ∀ i, row (i % m) = row i)
    (checks : ∀ i : Fin m, stepTest s (row i) (row (i + 1 : ℕ)) (dig i))
    (rot : ∀ i : Fin m, 0 < i.val → ∃ k : Fin m, dig ((k + i) % m) ≠ dig k) :
    FirstReturn (val (row 0) t) m := by
  have stp (i : ℕ) : decimalMap (val (row i) t) = val (row (i + 1)) t ∧
      val (row i) t % 10 = dig (i % m) := by
    have h := step_sound hs (checks ⟨i % m, Nat.mod_lt _ hm⟩)
    have e1 : row (i % m + 1) = row (i + 1) := by
      rw [← hrow (i % m + 1), Nat.mod_add_mod, hrow]
    simp only [] at h
    rw [hrow i, e1] at h
    exact h
  have walk (i : ℕ) : decimalMap^[i] (val (row 0) t) = val (row i) t := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      exact (stp i).1
  refine ⟨hm, ?_, ?_⟩
  · rw [walk m, ← hrow m, Nat.mod_self]
  · intro i hpos hlt eq
    obtain ⟨k, hk⟩ := rot ⟨i, hlt⟩ hpos
    apply hk
    have h1 : decimalMap^[k + i] (val (row 0) t) = decimalMap^[k] (val (row 0) t) := by
      rw [Function.iterate_add_apply, eq]
    rw [walk, walk] at h1
    have a := (stp (k + i)).2
    have b := (stp k).2
    rw [h1, b, Nat.mod_eq_of_lt k.isLt] at a
    exact a.symm

theorem all_lengths (word : List ℕ) (rows : List Line) (D R R0 e delta k : ℕ)
    (hm : 0 < word.length) (hd : 0 < delta)
    (hR : R % (10 * D) = R0) (hk : R ≤ 10 ^ k) (hke : k ≤ e)
    (first : 10 ^ e % (10 * D) = R0)
    (again : 10 ^ (e + delta) % (10 * D) = R0)
    (checks : ∀ i : Fin word.length,
      stepTest (R, 10 * D) (rows.getD (i % word.length) (0, 0))
        (rows.getD ((i + 1) % word.length) (0, 0)) (word.getD i 0))
    (rot : ∀ i : Fin word.length, 0 < i.val →
      ∃ k : Fin word.length, word.getD ((k + i) % word.length) 0 ≠ word.getD k 0) :
    ArbitrarilyLargeStarts word.length := by
  have periodic (n : ℕ) : 10 ^ (e + n * delta) ≡ 10 ^ e [MOD 10 * D] := by
    induction n with
    | zero => simp; rfl
    | succ n ih =>
      have rep : 10 ^ (e + delta) ≡ 10 ^ e [MOD 10 * D] := again.trans first.symm
      rw [show e + (n + 1) * delta = (e + n * delta) + delta by ring, pow_add]
      exact (ih.mul_right (10 ^ delta)).trans (pow_add 10 e delta ▸ rep)
  intro B
  set E := e + B * delta with hE
  have hmod : R ≡ 10 ^ E [MOD 10 * D] := by
    have h1 : 10 ^ E % (10 * D) = R0 := Eq.trans (periodic B) first
    exact hR.trans h1.symm
  have hle : R ≤ 10 ^ E :=
    le_trans hk (Nat.pow_le_pow_right (by decide) (le_trans hke (Nat.le_add_right _ _)))
  have hdvd : 10 * D ∣ 10 ^ E - R := (Nat.modEq_iff_dvd' hle).mp hmod
  have hs : val (R, 10 * D) ((10 ^ E - R) / (10 * D)) = 10 ^ E := by
    unfold val
    dsimp only
    rw [Nat.mul_div_cancel' hdvd]
    omega
  have hret := orbit_sound (row := fun i => rows.getD (i % word.length) (0, 0))
    (dig := fun i => word.getD i 0) hm hs (fun i => by simp only [Nat.mod_mod])
    (fun i => by
      have h := checks i
      simp only [Nat.mod_eq_of_lt i.isLt] at h
      simp only [Nat.mod_eq_of_lt i.isLt]
      exact h) rot
  refine ⟨_, lt_of_lt_of_le (b := 10 ^ E) ?_ ?_, hret⟩
  · exact lt_of_lt_of_le (Nat.lt_pow_self (n := B) (a := 10) (by decide))
      (Nat.pow_le_pow_right (by decide)
        (by have := Nat.mul_le_mul_left B hd; rw [hE]; omega))
  · have h := checks ⟨0, hm⟩
    exact hs.symm.le.trans (Nat.add_le_add h.1 (Nat.mul_le_mul_right _ h.2.1))

set_option maxRecDepth 8192

/-- For every bound there is a larger integer whose first return under the map happens after
exactly 7 steps (last digits of the orbit: 6666888). -/
theorem exactPeriod7 : ArbitrarilyLargeStarts 7 := by
  apply all_lengths [6, 6, 6, 6, 8, 8, 8]
    [(13129606, 46891400), (12865356, 45947650), (12442556, 44437650), (11766076, 42021650), (10683708, 38156050), (11088658, 39602300), (11817568, 42205550)]
    2907859 8142010 8142010 74662 1403780 7
  · decide
  · decide
  · decide
  · decide
  · decide
  · apply binary_remainder
    decide +kernel
  · apply binary_remainder
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms exactPeriod7

/-- For every bound there is a larger integer whose first return under the map happens after
exactly 8 steps (last digits of the orbit: 44688488). -/
theorem exactPeriod8 : ArbitrarilyLargeStarts 8 := by
  apply all_lengths [4, 4, 6, 8, 8, 4, 8, 8]
    [(278701354, 351064600), (250358634, 315362850), (210678826, 265380400), (197262858, 248481050), (215249878, 271138300), (247626514, 311921350), (206853858, 260562300), (232513678, 292884550)]
    17612759 139823260 139823260 619983 8674908 9
  · decide
  · decide
  · decide
  · decide
  · decide
  · apply binary_remainder
    decide +kernel
  · apply binary_remainder
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms exactPeriod8

/-- For every bound there is a larger integer whose first return under the map happens after
exactly 9 steps (last digits of the orbit: 446888666). -/
theorem exactPeriod9 : ArbitrarilyLargeStarts 9 := by
  apply all_lengths [4, 4, 6, 8, 8, 8, 6, 6, 6]
    [(91379304, 2842131650), (81516834, 2535383400), (67709376, 2105935850), (61920808, 1925896450), (65043258, 2023012700), (70663668, 2197821950), (80780406, 2512478600), (82834456, 2576364850), (86120936, 2678582850)]
    144360091 46414190 46414190 1586745 144360090 8
  · decide
  · decide
  · decide
  · decide
  · decide
  · apply binary_remainder
    decide +kernel
  · apply binary_remainder
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms exactPeriod9

/-- For every bound there is a larger integer whose first return under the map happens after
exactly 10 steps (last digits of the orbit: 4468684888). -/
theorem exactPeriod10 : ArbitrarilyLargeStarts 10 := by
  apply all_lengths [4, 4, 6, 8, 6, 8, 4, 8, 8, 8]
    [(12850732354, 25694088700), (11556788634, 23106943950), (9745267426, 19484941300), (9158191218, 18311125850), (10050507526, 20095246300), (9646575378, 19287613850), (10929599014, 21852924700), (8867201958, 17729314350), (9526726858, 19047985600), (10713871678, 21421593850)]
    1286478023 6434236660 6434236660 45724842 1286478022 10
  · decide
  · decide
  · decide
  · decide
  · decide
  · apply binary_remainder
    decide +kernel
  · apply binary_remainder
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms exactPeriod10

/-- For every bound there is a larger integer whose first return under the map happens after
exactly 11 steps (last digits of the orbit: 44686688488). -/
theorem exactPeriod11 : ArbitrarilyLargeStarts 11 := by
  apply all_lengths [4, 4, 6, 8, 6, 6, 8, 8, 4, 8, 8]
    [(205200563554, 206225834600), (184582702584, 185504957850), (155717697226, 156495730400), (146450229168, 147181958050), (160912326106, 161716313900), (154761635376, 155534891650), (144920530208, 145644616050), (158158867978, 158949098300), (181987875964, 182897166350), (152084939958, 152844822300), (171054805528, 171909469550)]
    10321121059 102698086390 102698086390 1078197968 1664696940 12
  · decide
  · decide
  · decide
  · decide
  · decide
  · apply binary_remainder
    decide +kernel
  · apply binary_remainder
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms exactPeriod11

/-- For every bound there is a larger integer whose first return under the map happens after
exactly 12 steps (last digits of the orbit: 686666684846). -/
theorem exactPeriod12 : ArbitrarilyLargeStarts 12 := by
  apply all_lengths [6, 8, 6, 6, 6, 6, 6, 8, 4, 8, 4, 6]
    [(337793923176, 1155932971450), (322270142568, 1102810494650), (361886122106, 1238376630700), (360817660856, 1234720349450), (359108122856, 1228870299450), (356372862056, 1219510219450), (351996444776, 1204534091450), (344994177128, 1180572286650), (402789384314, 1378347856300), (345705003528, 1183004739150), (404068871834, 1382726270800), (347496286056, 1189134519450)]
    74668225967 218200134510 218200134510 89136975081 74668225966 12
  · decide
  · decide
  · decide
  · decide
  · decide
  · apply binary_remainder
    decide +kernel
  · apply binary_remainder
    decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms exactPeriod12

end A394429
