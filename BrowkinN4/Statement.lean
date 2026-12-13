module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # The four-term Browkin–Brzeziński problem over the integers -/

@[expose] public section
noncomputable section

namespace BrowkinBrzezinskiN4

/-- Product of distinct prime divisors. The empty product is one. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Primitive zero sum of four nonzero integers with no vanishing
nonempty proper subsum. The gcd is normalized to be nonnegative. -/
def AdmissibleFourTuple (a : Fin 4 → ℤ) : Prop :=
  (∀ i, a i ≠ 0) ∧ Finset.univ.gcd a = 1 ∧ ∑ i, a i = 0 ∧
  ∀ s : Finset (Fin 4), s.Nonempty → s ⊂ Finset.univ → ∑ i ∈ s, a i ≠ 0

/-- Natural logarithm of the largest absolute value. -/
def tupleH (a : Fin 4 → ℤ) : ℝ := Real.log ((⨆ i, |a i| : ℤ) : ℝ)

/-- Natural logarithm of the radical of the absolute product. -/
def tupleP (a : Fin 4 → ℤ) : ℝ := Real.log (rad (∏ i, (a i).natAbs) : ℝ)

end BrowkinBrzezinskiN4
