module

public import BrowkinN4.Statement
import BrowkinN4.Lines
import BrowkinN4.Primes
import OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException
import OAI.NumberTheory.Vojta.Unbounded.Four.EvaluationField

/-! # Descent to primitive integers

Normalize over ℚ, then use the equivalence of ℚ with the bottom
intermediate field in the fixed algebraic closure. The two directions
of the radical comparison give equality under a field isomorphism.
-/

namespace BrowkinBrzezinskiN4
open OAI.NumberTheory.Vojta.Unbounded Four

private lemma normalizeTuple (a : Fin 4 → ℤ) (ha : AdmissibleFourTuple a)
    (t : ℚ) (hne : t ≠ 0) (h0 : t * a 0 = 1) (j : ℚ →+* K) :
    ∃ x, coords x = (fun i => j (t * a i)) ∧ U x ∧
      ∀ c : ℝ, 3 < c → x ∉ exceptional c := by
  let y := fun i => j (t * a i)
  have sums (I : Finset (Fin 4)) : ∑ i ∈ I, y i = j (t * (∑ i ∈ I, a i : ℤ)) := by
    rw [Int.cast_sum, Finset.mul_sum, map_sum]
  have z : ∑ i, y i = 0 := by rw [sums,ha.2.2.1]; simp
  have o : y 0 = 1 := by dsimp only [y]; rw [h0,map_one]
  let x : Fin 2 → K := ![y 1, y 2]
  have eq : coords x = y := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at z
    funext i
    fin_cases i
    · exact o.symm
    · rfl
    · rfl
    · change -1 - y 1 - y 2 = y 3
      change y 0 + (y 1 + (y 2 + y 3)) = 0 at z
      linear_combination o - z
  refine ⟨x, eq, ?_, ?_⟩
  · intro i
    rw [eq]
    exact (map_ne_zero j).mpr (mul_ne_zero hne (Int.cast_ne_zero.mpr (ha.1 i)))
  · intro c hc he
    obtain ⟨I,hi,hs,hz⟩ := Geometry.splitException hc he
    rw [eq,sums,map_eq_zero_iff j j.injective] at hz
    exact ha.2.2.2 I hi hs (Int.cast_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne))

public theorem sharpUpper (c : ℝ) (hc : 3 < c) :
    ∃ C : ℝ, ∀ a, AdmissibleFourTuple a → tupleH a ≤ c * tupleP a + C := by
  let E : Num := ⊥
  have : NumberField E := NumberField.mk
  let e := (IntermediateField.botEquiv ℚ K).symm
  let j : ℚ →+* K := E.val.toRingHom.comp e.toRingEquiv.toRingHom
  obtain ⟨C,hC⟩ := (minimal_four_term_exception.1 c (by linarith)).upper 1 one_pos
  refine ⟨C * cost 1 E, fun a ha => ?_⟩
  let r := fun i => (a i : ℚ)
  have nr (i) : r i ≠ 0 := Int.cast_ne_zero.mpr (ha.1 i)
  let t := (r 0)⁻¹
  have nt : t ≠ 0 := inv_ne_zero (nr 0)
  obtain ⟨x,eq,hx,good⟩ := normalizeTuple a ha t nt (inv_mul_cancel₀ (nr 0)) j
  have mem (i) : coords x i ∈ E := by rw [eq]; exact (e (t * r i)).property
  have iden : (fun i => (⟨coords x i,mem i⟩ : E)) =
      (fun i => e.toRingEquiv.toRingHom ((t • r) i)) :=
    funext fun i => Subtype.ext (congrFun eq i)
  have est := hC E x hx (good c hc) mem
  rw [hgt_eq mem, Four.rad_eq mem, iden, tupleHeight_map, tupleHeight_smul _ nt] at est
  have ne (i) : (t • r) i ≠ 0 := mul_ne_zero nt (nr i)
  have rd : radical (fun i => e.toRingEquiv.toRingHom ((t • r) i)) = radical (t • r) := by
    apply le_antisymm (radical_map_le _ ne)
    have back := radical_map_le e.symm.toRingEquiv.toRingHom
      (a := fun i => e.toRingEquiv.toRingHom ((t • r) i))
      (fun i => (map_ne_zero _).mpr (ne i))
    rw [show (fun i => e.symm.toRingEquiv.toRingHom (e.toRingEquiv.toRingHom ((t • r) i))) =
      t • r from funext fun i => e.symm_apply_apply _] at back
    exact back
  have ht : tupleHeight r = tupleH a := by
    change Height.logHeight (Int.cast ∘ a : Fin 4 → ℚ) / _ = _
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one ha.2.1, Module.finrank_self, Nat.cast_one, div_one]
    rfl
  rw [ht,rd,radical_smul _ nt,show radical r = tupleP a from rationalRadical a ha] at est
  exact est

end BrowkinBrzezinskiN4
