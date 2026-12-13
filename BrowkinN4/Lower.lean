module

public import BrowkinN4.Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-! # A dyadic family with unbounded excess at the endpoint -/

namespace BrowkinBrzezinskiN4
open Finset Real

private def family (t : ℕ) : Fin 4 → ℤ :=
  ![(t : ℤ)^3, -((t : ℤ) - 1)^3, -3 * t * ((t : ℤ) - 1), -1]

private lemma good {t : ℕ} (ht : 1 < t) : AdmissibleFourTuple (family t) := by
  have h : 0 < (t : ℤ) - 1 := by omega
  have negs (i : Fin 4) (hi : i ≠ 0) : family t i < 0 := by
    fin_cases i
    · contradiction
    · change -((t:ℤ)-1)^3 < 0; exact neg_neg_of_pos (by positivity)
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by decide : (-3:ℤ) < 0) (by positivity : (0:ℤ) < t)) h
    · exact neg_one_lt_zero
  have z : ∑ i, family t i = 0 := by simp [Fin.sum_univ_succ, family]; ring
  have neg (s : Finset (Fin 4)) (hs : s.Nonempty) (h0 : 0 ∉ s) : ∑ i ∈ s, family t i < 0 :=
    sum_neg (fun i hi => negs i (by rintro rfl; contradiction)) hs
  refine ⟨fun i => ?_, ?_, z, ?_⟩
  · by_cases hi : i = 0
    · subst i; simp [family, ht.ne_zero]
    exact (negs i hi).ne
  · rw [← Finset.normalize_gcd, normalize_eq_one]
    have hd : univ.gcd (family t) ∣ family t 3 := gcd_dvd (mem_univ 3)
    exact isUnit_of_dvd_one (by simpa [family] using hd)
  · intro s hs hsub hz
    by_cases h0 : 0 ∈ s
    · have hc := neg (univ \ s) (sdiff_nonempty.mpr hsub.2) (by simp [h0])
      rw [sum_sdiff_eq_sub hsub.1, z, hz] at hc
      simp at hc
    exact (neg s hs h0).ne hz

private lemma liftThree (j : ℕ) :
    ∃ d : ℕ, 0 < d ∧ 2^(2 * 3^j) = 1 + 3^(j+1)*d := by
  induction j with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ j ih =>
    obtain ⟨d, hd, h⟩ := ih
    refine ⟨d * (1 + 3^(j+1)*d + 3 * (3^j*d)^2), by positivity, ?_⟩
    rw [pow_succ 3 j, ← mul_assoc, pow_mul, h]
    ring

public lemma tupleP_nonneg (a : Fin 4 → ℤ) : 0 ≤ tupleP a := by
  apply log_nonneg
  exact_mod_cast (show 1 ≤ rad _ from Nat.succ_le_of_lt
    (prod_pos fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos))

private lemma excess (M : ℝ) : ∃ a, AdmissibleFourTuple a ∧ M < tupleH a - 3 * tupleP a := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (exp (M/3) * 6) (by norm_num : (1:ℝ) < 3)
  obtain ⟨d,hd,he⟩ := liftThree j
  let k := 2 * 3^j
  let t := 2^k
  have ht : 1 < t := by change 1 < 2^(2*3^j); rw [he]; exact lt_add_of_pos_right _ (by positivity)
  refine ⟨family t, good ht, ?_⟩
  have he' : t - 1 = 3^(j+1)*d := by change 2^(2*3^j) - 1 = _; omega
  have rd : rad (∏ i, (family t i).natAbs) ∣ 6*d := by
    rw [rad, Nat.prod_primeFactors_dvd_iff (by positivity)]
    intro p hp
    obtain ⟨pr,hp,-⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pr, ?_, by positivity⟩
    have f : ((t : ℤ) - 1).natAbs = t - 1 := by omega
    simp only [Fin.prod_univ_succ, family, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, prod_empty, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_natCast, f, Int.natAbs_one, mul_one] at hp
    have h2 (h : p ∣ t) : p ∣ 6*d := dvd_mul_of_dvd_left ((pr.dvd_of_dvd_pow h).trans (by decide : 2 ∣ 6)) _
    have h3 (h : p ∣ 3) : p ∣ 6*d := dvd_mul_of_dvd_left (h.trans (by decide : 3 ∣ 6)) _
    have h1 (h : p ∣ t-1) : p ∣ 6*d := by
      rw [he'] at h
      exact (pr.dvd_mul.mp h).elim (fun u => h3 (pr.dvd_of_dvd_pow u)) (dvd_mul_of_dvd_right · _)
    simp only [pr.dvd_mul] at hp
    rcases hp with u | u | (u | u) | u
    · exact h2 (pr.dvd_of_dvd_pow u)
    · exact h1 (pr.dvd_of_dvd_pow u)
    · exact h3 u
    · exact h2 u
    · exact h1 u
  have hu : tupleP (family t) ≤ log (6*d : ℝ) := by
    apply log_le_log
    · exact_mod_cast (show 0 < rad _ from prod_pos fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos)
    exact_mod_cast Nat.le_of_dvd (by positivity) rd
  have hl : 3 * log t ≤ tupleH (family t) := by
    rw [← show ((3 : ℕ) : ℝ) = 3 by norm_num, ← log_pow]
    apply log_le_log (by positivity)
    have hb := le_ciSup (Set.finite_range (fun i => |family t i|)).bddAbove 0
    simp only [family, Matrix.cons_val_zero, abs_pow, Int.abs_natCast] at hb
    exact_mod_cast hb
  have lt : exp (M/3) * (6*d) < t := by
    rw [← mul_assoc]
    have hh : (3:ℝ)^j * d < t := by
      exact_mod_cast (show 3^j * d < t by
        rw [pow_succ] at he'
        have ht1 : t = t - 1 + 1 := by omega
        nlinarith)
    exact (mul_lt_mul_of_pos_right hj (by positivity : 0 < (d:ℝ))).trans hh
  rw [← log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp] at lt
  linarith

public theorem sharpLower (M : ℝ) :
    ∃ a, AdmissibleFourTuple a ∧ M < tupleH a - 3 * tupleP a := excess M

end BrowkinBrzezinskiN4
