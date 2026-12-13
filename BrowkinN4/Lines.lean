module

public import BrowkinN4.Wronskian
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorTheory
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Lines and the exceptional locus

When the Wronskian vanishes the affine coordinates are linearly dependent
with the constant function. On a line each coordinate section has a single
zero. If there are only two marks, evaluation at the second mark splits
the original relation into two vanishing sums.
-/

namespace BrowkinBrzezinskiN4.Geometry
open OAI.NumberTheory.Vojta.Unbounded.Four MvPolynomial
variable (s : Curve)

private lemma affineLine {i j : Fin 2} (hne : i ≠ j) (a b : K)
    (eq : s.χ i - algebraMap K s.Fn a * s.χ j = algebraMap K s.Fn b) :
    s.m = 1 := by
  let p : Poly := X i - C a * X j - C b
  have dvd : s.poly ∣ p := by
    rw [← s.aeval_ker]
    simp [p, eq]
  have ne : p ≠ 0 := by
    intro h
    have h1 := congrArg (eval (fun k => if k = i then (1 : K) else 0)) h
    have h0 := congrArg (eval (fun _ => (0 : K))) h
    simp [p, hne.symm] at h1 h0
    simp [h0] at h1
  apply le_antisymm _ s.m_pos
  refine (totalDegree_le_of_dvd_of_isDomain dvd ne).trans ((totalDegree_sub _ _).trans
    (max_le ((totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))) ?_))
  all_goals simp

variable [RiemannRochBounds]

private lemma lineOfZero (δ : Derivation K s.Fn s.Fn) (E : Divisor s.Fn)
    (hl : ∀ P : Place s.Fn, ∃ h : s.Fn, h ≠ 0 ∧ P.ord h = - E P ∧ LowGenus.Live (h • δ) P)
    (hw : W δ (s.χ 0) (s.χ 1) = 0) : s.m = 1 := by
  by_cases hx : δ (s.χ 0) = 0
  · obtain ⟨b,hb⟩ := constants hl hx
    exact affineLine s (i := 0) (j := 1) (by decide) 0 b (by simp [hb])
  have dh : δ (δ (s.χ 1) / δ (s.χ 0)) = 0 := by
    rw [δ.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [show δ (s.χ 0) * δ (δ (s.χ 1)) - δ (s.χ 1) * δ (δ (s.χ 0)) = 0 from hw, mul_zero]
  obtain ⟨a,ha⟩ := constants hl dh
  have db : δ (s.χ 1 - algebraMap K s.Fn a * s.χ 0) = 0 := by
    rw [map_sub, δ.leibniz, δ.map_algebraMap, smul_zero, add_zero, smul_eq_mul,
      ha, div_mul_cancel₀ _ hx, sub_self]
  obtain ⟨b,hb⟩ := constants hl db
  exact affineLine s (i := 1) (j := 0) (by decide) a b hb.symm

private lemma lineSplit (hm : s.m = 1) (hr : s.r ≤ 2)
    {x} (hx : x ∈ locus s.poly) :
    ∃ I : Finset (Fin 4), I.Nonempty ∧ I ⊂ Finset.univ ∧ ∑ i ∈ I, coords x i = 0 := by
  classical
  let D := lineDiv s.f
  have d : deg D = 1 := by simp [D, s.deg_lineDiv, hm]
  have d0 : 0 ≤ D := by
    simpa [Curve.f, coords, D] using neg_divs_le_lineDiv s.f 0
  obtain ⟨O,ho⟩ := exists_coeff_pos (show 0 < deg D by omega)
  have os : D = Finsupp.single O 1 := by
    apply Eq.symm
    exact eq_of_le_of_deg_eq ((single_le_divisor d0).mpr ho) (by simp [d])
  have mo : O ∈ marks s.f := mem_marks_iff.mpr ⟨0, by
    change -O.ord 1 < D O
    simpa using ho⟩
  have nc : ∃ i, Nonconstant (s.f i) := by
    by_contra! hn
    have le : D ≤ 0 := by
      refine lineDiv_le_iff.mpr fun i => ?_
      obtain ⟨c, hc⟩ := not_nonconstant_iff.mp (hn i)
      simp [← hc]
    have := deg_mono le
    simp [d] at this
  obtain ⟨i,hi⟩ := nc
  obtain ⟨P,hp⟩ := hi.exists_zero
  have pm : P ∈ marks s.f := mem_marks_iff.mpr ⟨i,
    (neg_neg_of_pos hp).trans_le (d0 P)⟩
  have po : P ≠ O := by
    rintro rfl
    have h := coeff_le_deg (lineDiv_add_divs_nonneg s.f i) P
    rw [map_add, s.deg_lineDiv, hm, deg_divs, Finsupp.add_apply, divs_apply] at h
    change D P + _ ≤ _ at h
    omega
  have all : ({P,O} : Set _) = marks s.f := Set.eq_of_subset_of_ncard_le
    (Set.insert_subset pm (Set.singleton_subset_iff.mpr mo)) (by rw [Set.ncard_pair po]; exact hr)
    (marks_finite _)
  have rp (j) : P.Reg (s.f j) := by
    have h : -P.ord (s.f j) ≤ D P := neg_ord_le_lineDiv _ _ _
    rw [os, Finsupp.single_eq_of_ne po] at h
    exact neg_nonpos.mp h
  have vanished (j) (hj : Nonconstant (s.f j)) : P.res (s.f j) = 0 := by
    obtain ⟨Q,hq⟩ := hj.exists_zero
    have qm : Q ∈ marks s.f := mem_marks_iff.mpr ⟨j,
      (neg_neg_of_pos hq).trans_le (d0 Q)⟩
    rw [← all, Set.mem_insert_iff, Set.mem_singleton_iff] at qm
    rcases qm with rfl | rfl
    · exact (Q.res_eq_zero_iff (rp j)).mpr (.inr hq)
    have h := coeff_le_deg (lineDiv_add_divs_nonneg s.f j) Q
    rw [map_add, s.deg_lineDiv, hm, deg_divs, Finsupp.add_apply, divs_apply] at h
    change D Q + _ ≤ _ at h
    omega
  obtain ⟨Q,hQ⟩ := s.exists_lift hx
  let I := Finset.univ.filter (fun j => ¬ Nonconstant (s.f j))
  refine ⟨I, ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Curve.f,coords]⟩⟩,
    ⟨Finset.subset_univ _, fun h => (Finset.mem_filter.mp (h (Finset.mem_univ i))).2 hi⟩, ?_⟩
  have eq : ∑ j, s.f j = 0 := by simp [Fin.sum_univ_succ, Curve.f, coords]
  rw [← hQ]
  calc
    _ = ∑ j ∈ I, P.res (s.f j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨c,hc⟩ := not_nonconstant_iff.mp (Finset.mem_filter.mp hj).2
      simp [← hc]
    _ = ∑ j, P.res (s.f j) := Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
      vanished j (by exact of_not_not fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    _ = 0 := by rw [← P.res_sum (fun j _ => rp j), eq, P.res_zero]

omit [RiemannRochBounds] in
public theorem splitException {c : ℝ} (hc : 3 < c) {x} (he : x ∈ exceptional c) :
    ∃ I : Finset (Fin 4), I.Nonempty ∧ I ⊂ Finset.univ ∧ ∑ i ∈ I, coords x i = 0 := by
  have := functionFieldTheory
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp he
  obtain ⟨⟨s,hs,rfl⟩,hx⟩ := Set.mem_iUnion.mp hp
  have hg : genus s.Fn = 0 ∨ genus s.Fn = 1 := hs.imp And.left And.left
  obtain ⟨δ,E,hd,hl⟩ := velocity hg
  have lower : (0 : ℝ) < s.m := by exact_mod_cast s.m_pos
  by_cases hw : W δ (s.χ 0) (s.χ 1) = 0
  · have hm := lineOfZero s δ E hl hw
    have hr : s.r ≤ 2 := by
      by_contra! high
      have h : (3 : ℝ) ≤ s.r := by exact_mod_cast high
      rcases hs with ⟨_,h⟩ | ⟨_,h⟩ <;> rw [hm,Nat.cast_one] at h <;> nlinarith
    exact lineSplit s hm hr hx
  have bound := wronskianBound s δ E hl hw
  rw [hd] at bound
  rcases hs with ⟨hg,hm⟩ | ⟨hg,hm⟩
  · change genus s.Fn = 0 at hg
    rw [hg] at bound
    have h : (s.m : ℝ) ≤ 3 * ((s.r : ℝ) - 2) := by exact_mod_cast (show
      (s.m : ℤ) ≤ 3 * ((s.r : ℤ) - 2) by omega)
    nlinarith
  · change genus s.Fn = 1 at hg
    rw [hg] at bound
    have h : (s.m : ℝ) ≤ 3 * (s.r : ℝ) := by exact_mod_cast (show
      (s.m : ℤ) ≤ 3 * (s.r : ℤ) by omega)
    nlinarith

end BrowkinBrzezinskiN4.Geometry
