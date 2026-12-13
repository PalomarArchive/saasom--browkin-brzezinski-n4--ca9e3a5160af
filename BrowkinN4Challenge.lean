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

/-- Every slope above three admits a uniform additive constant. -/
theorem browkin_brzezinski_four_upper (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ a, AdmissibleFourTuple a → tupleH a ≤ (3 + η) * tupleP a + C := by
  sorry

/-- Slopes approaching three from below occur at unbounded heights. -/
theorem browkin_brzezinski_four_lower (η : ℝ) (hη : 0 < η) (M : ℝ) :
    ∃ a, AdmissibleFourTuple a ∧ M < tupleH a ∧ (3 - η) * tupleP a < tupleH a := by
  sorry

/-- No fixed additive constant works at slope three. -/
theorem browkin_brzezinski_four_slope_three_unbounded (M : ℝ) :
    ∃ a, AdmissibleFourTuple a ∧ M < tupleH a - 3 * tupleP a := by
  sorry

/-- The infimum of uniform affine slopes is exactly three. -/
theorem browkin_brzezinski_four_exact_limsup :
    IsGLB {c : ℝ | ∃ C : ℝ, ∀ a, AdmissibleFourTuple a →
      tupleH a ≤ c * tupleP a + C} 3 := by
  sorry

end BrowkinBrzezinskiN4
