module

public import BrowkinN4.Statement
public import OAI.NumberTheory.Vojta.Unbounded.RadicalExtension
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # Primitive rational representatives and finite places -/

namespace BrowkinBrzezinskiN4
open NumberField IsDedekindDomain Rat.HeightOneSpectrum OAI.NumberTheory.Vojta.Unbounded

private abbrev Spec := HeightOneSpectrum (𝓞 ℚ)

private lemma generator (v : Spec) : v.asIdeal = Ideal.span {(natGenerator v : 𝓞 ℚ)} := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  rw [← v.asIdeal.comap_map_of_bijective _ e.bijective, ← span_natGenerator]
  rw [← Ideal.map_symm, Ideal.map_span, Set.image_singleton, map_natCast]

private lemma unit_iff (v : Spec) (a : ℤ) :
    v.valuation ℚ (a : ℚ) = 1 ↔ ¬ natGenerator v ∣ a.natAbs := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ), v.valuation_eq_one_iff_notMem,
    generator, Ideal.mem_span_singleton]
  apply not_congr
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have iff : ∀ x y, x ∣ y ↔ e x ∣ e y := fun x y => ⟨map_dvd e, fun h => by
    simpa only [RingEquiv.symm_apply_apply] using map_dvd e.symm h⟩
  rw [iff, map_natCast, map_intCast, Int.cast_id, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

private lemma support_iff (a : Fin 4 → ℤ) (ha : AdmissibleFourTuple a) (v : Spec) :
    (¬ ∀ i j, v.valuation ℚ (a i : ℚ) = v.valuation ℚ (a j : ℚ)) ↔
      natGenerator v ∈ (∏ i, (a i).natAbs).primeFactors := by
  have pr := prime_natGenerator v
  have pos : (∏ i, (a i).natAbs) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => Int.natAbs_ne_zero.mpr (ha.1 i))
  rw [Nat.mem_primeFactors, and_iff_right pr, and_iff_left pos, pr.prime.dvd_finsetProd_iff]
  constructor
  · contrapose!
    intro h i j
    rw [(unit_iff v _).mpr (h i (Finset.mem_univ _)), (unit_iff v _).mpr (h j (Finset.mem_univ _))]
  · rintro ⟨i,_,hi⟩ he
    have hd : (natGenerator v : ℤ) ∣ Finset.univ.gcd a := by
      apply Finset.dvd_gcd
      intro j _
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      exact of_not_not fun hn => (unit_iff v _).mp ((he i j).trans ((unit_iff v _).mpr hn)) hi
    rw [ha.2.1, ← Int.natAbs_dvd_natAbs, Int.natAbs_one, Int.natAbs_natCast] at hd
    exact pr.ne_one (Nat.eq_one_of_dvd_one hd)

/-- Each prime divisor contributes once, with coefficient log p. -/
public theorem rationalRadical (a : Fin 4 → ℤ) (ha : AdmissibleFourTuple a) :
    radical (fun i => (a i : ℚ)) = tupleP a := by
  classical
  let S := (∏ i, (a i).natAbs).primeFactors
  let e : Spec ≃ Nat.Primes := primesEquiv
  let u (p : S) : Spec := e.symm ⟨p, (Nat.mem_primeFactors.mp p.2).1⟩
  have eu (p : S) : natGenerator (u p) = p := congrArg Subtype.val (e.apply_symm_apply _)
  have inj : Function.Injective (natGenerator (R := 𝓞 ℚ)) :=
    fun _ _ h => e.injective (Subtype.ext h)
  unfold radical tupleP rad
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  rw [finsum_eq_sum_of_support_subset _ (s := S.attach.image u)]
  · rw [Finset.sum_image (show Set.InjOn u _ from fun p _ q _ h => Subtype.ext
      ((eu p).symm.trans ((congrArg natGenerator h).trans (eu q)))),
      ← Finset.sum_attach S (fun i => Real.log (i : ℝ))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ite_eq_right ((support_iff a ha (u p)).mpr (by rw [eu]; exact p.2)), generator,
      Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, eu]
    simp
  · intro v hv
    have h : natGenerator v ∈ S := by
      apply (support_iff a ha v).mp
      intro he
      exact hv (ite_eq_left he)
    exact Finset.mem_image.mpr ⟨⟨_,h⟩,Finset.mem_attach _ _,inj (eu _)⟩

end BrowkinBrzezinskiN4
