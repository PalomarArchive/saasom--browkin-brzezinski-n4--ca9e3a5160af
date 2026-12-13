module

public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.VectorField
import all OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Jets
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.RegularDerivation
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-! # Vector fields for the two genera tested by the exceptional locus

The derivative with respect to a simple-pole parameter is regular everywhere.
At its pole, multiply by the square of the parameter to get a live field.
-/

namespace BrowkinBrzezinskiN4.Geometry
open OAI.NumberTheory.Vojta.Unbounded.Four LowGenus

variable {F : Type} [Field F] [Algebra K F] [RiemannRochBounds] [IsCurve F]

local notation "C" => algebraMap K F

private theorem line_regular {O : Place F} {x : F} (hx : Leading O 1 x)
    (δ : Derivation K F F) (hd : Below O 2 (δ x)) {P : Place F} {z : F}
    (hz : P.Reg z) : P.Reg (δ z) := by
  refine regular_of_filtered (O := O) ?_ hz
  intro n f hf
  induction n generalizing f with
  | zero =>
    obtain ⟨c,rfl⟩ := constant_of_reg hf.reg_all
    rw [δ.map_algebraMap]
    exact .zero
  | succ n ih =>
    have lead : Leading O (n+1) (x^(n+1)) := by simpa using hx.pow (n+1)
    obtain ⟨c,hc⟩ := hf.cancel lead
    have hb : Below O (n+1+1) (δ (x^(n+1))) := by
      rw [δ.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel,
        ← map_natCast C]
      have hn : Below O n (x^n) := by simpa using (hx.pow n).toBelow
      exact (hn.mul hd).cmul _
    have he : δ f = δ (f - C c * x^(n+1)) + C c * δ (x^(n+1)) := by
      rw [map_sub, δ.leibniz, δ.map_algebraMap, smul_zero, add_zero, smul_eq_mul,
        sub_add_cancel]
    rw [he]
    exact ((ih hc).mono (Nat.le_succ _)).add (hb.cmul _)

/-- A global derivative with local frames and their orders of rescaling. -/
public theorem velocity (hg : genus F = 0 ∨ genus F = 1) :
    ∃ (δ : Derivation K F F) (E : Divisor F), deg E = 2 - 2 * (genus F : ℤ) ∧
      ∀ P : Place F, ∃ h : F, h ≠ 0 ∧ P.ord h = - E P ∧ Live (h • δ) P := by
  rcases hg with hg | hg
  · obtain ⟨O⟩ := nonempty_place F
    obtain ⟨x,hx⟩ := exists_line hg O
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have ai : AlgebraicIndependent K (fun _ : Unit => x) :=
      algebraicIndependent_unique_type_iff.mpr (hx.nonconstant (by decide)).transcendental
    obtain ⟨δ,hd⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.derivation_of_independent
      ai (fun _ => (1 : F))
    have dx : δ x = 1 := hd ()
    refine ⟨δ, Finsupp.single O 2, by simp [hg], fun P => ?_⟩
    by_cases hp : P = O
    · subst P
      refine ⟨x^2, pow_ne_zero _ hx.ne, by rw [O.ord_pow,hx.ord]; simp,
        line_regular hx _ ?_, x, ?_⟩
      · simp only [Derivation.smul_apply, smul_eq_mul, dx, mul_one]
        exact (hx.pow 2).toBelow
      · simp only [Derivation.smul_apply, smul_eq_mul, dx, mul_one]
        exact ⟨pow_ne_zero _ hx.ne, by rw [O.ord_pow,hx.ord]; norm_num⟩
    · refine ⟨1, one_ne_zero, by simp [hp], ?_⟩
      rw [one_smul]
      exact Live.of_unit (line_regular hx δ (by rw [dx]; exact Leading.one.toBelow.mono (by decide)))
        (hx.reg hp) (by simp [dx])
  · obtain ⟨δ,hδ⟩ := exists_velocity hg
    exact ⟨δ,0,by simp [hg], fun P => ⟨1,one_ne_zero,by simp, by simpa using hδ P⟩⟩

public theorem constants {δ : Derivation K F F} {E : Divisor F}
    (hl : ∀ P : Place F, ∃ h : F, h ≠ 0 ∧ P.ord h = - E P ∧ Live (h • δ) P)
    {z : F} (hz : δ z = 0) : ∃ c : K, C c = z := by
  apply constant_of_reg
  intro P
  obtain ⟨h,-,-,live⟩ := hl P
  by_contra hn
  have hh := (live.order (not_le.mp hn).ne).1
  simp [Derivation.smul_apply, hz] at hh

end BrowkinBrzezinskiN4.Geometry
