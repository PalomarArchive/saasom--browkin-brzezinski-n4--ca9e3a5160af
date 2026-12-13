module

public import BrowkinN4.Statement
import BrowkinN4.Lower
import BrowkinN4.Upper
import Mathlib.Tactic.Linarith

/-! # Sharp four-term Browkin–Brzeziński inequalities -/

public section
namespace BrowkinBrzezinskiN4

/-- Every slope above three admits a uniform additive constant. -/
theorem browkin_brzezinski_four_upper (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ a, AdmissibleFourTuple a → tupleH a ≤ (3 + η) * tupleP a + C :=
  sharpUpper _ (by linarith)

/-- Slopes approaching three from below occur at unbounded heights. -/
theorem browkin_brzezinski_four_lower (η : ℝ) (hη : 0 < η) (M : ℝ) :
    ∃ a, AdmissibleFourTuple a ∧ M < tupleH a ∧ (3 - η) * tupleP a < tupleH a := by
  obtain ⟨a,ha,h⟩ := sharpLower (max 0 M)
  have h₁ := (le_max_right 0 M).trans_lt h
  have h₂ := (le_max_left 0 M).trans_lt h
  have p := tupleP_nonneg a
  exact ⟨a,ha,by linarith,by nlinarith⟩

/-- No fixed additive constant works at slope three. -/
theorem browkin_brzezinski_four_slope_three_unbounded (M : ℝ) :
    ∃ a, AdmissibleFourTuple a ∧ M < tupleH a - 3 * tupleP a :=
  sharpLower M

/-- The infimum of uniform affine slopes is exactly three. -/
theorem browkin_brzezinski_four_exact_limsup :
    IsGLB {c : ℝ | ∃ C : ℝ, ∀ a, AdmissibleFourTuple a →
      tupleH a ≤ c * tupleP a + C} 3 := by
  constructor
  · rintro c ⟨C,hC⟩
    by_contra! hc
    let η := (3-c)/2
    have hη : 0 < η := by unfold η; linarith
    obtain ⟨a,ha,large,lower⟩ := browkin_brzezinski_four_lower η hη (3 * (C/η) + C)
    have upper := hC a ha
    have eq : c = 3 - 2*η := by unfold η; ring
    rw [eq] at upper
    have small : tupleP a < C/η := (lt_div_iff₀ hη).mpr (by linarith)
    nlinarith [tupleP_nonneg a]
  · intro b hb
    by_contra! h
    have le : b ≤ 3 + (b-3)/2 := hb (browkin_brzezinski_four_upper _ (by linarith))
    linarith

end BrowkinBrzezinskiN4
