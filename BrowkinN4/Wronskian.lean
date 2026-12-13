module

public import BrowkinN4.Velocity
public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Places
public import OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionalLocus
import OAI.NumberTheory.Vojta.Unbounded.Four.ReducedDivisor
import all OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Jets

/-! # The logarithmic Wronskian bound

Write the Wronskian of (1,x,y) as a two by two determinant. Replacing
x or y by the last coordinate changes only its sign. This lets us omit
any coordinate of minimum order, including the constant section.
-/

namespace BrowkinBrzezinskiN4.Geometry
open OAI.NumberTheory.Vojta.Unbounded.Four LowGenus
noncomputable section

variable {F : Type} [Field F] [Algebra K F]

@[expose] public def W (δ : Derivation K F F) (x y : F) : F :=
  δ x * δ (δ y) - δ y * δ (δ x)

private lemma changeField (δ : Derivation K F F) (h x y : F) :
    W (h • δ) x y = h^3 * W δ x y := by
  simp only [W, Derivation.smul_apply, smul_eq_mul, δ.leibniz]
  ring

private lemma pair {P : Place F} {δ : Derivation K F F} {x y : F}
    (reg : ∀ {z}, P.Reg z → P.Reg (δ z))
    (hx : x ≠ 0) (hy : y ≠ 0)
    (rx : P.Reg (δ x / x)) (ry : P.Reg (δ y / y)) :
    P.Reg (W δ x y / (x*y)) := by
  have second (z : F) (nz : z ≠ 0) (rz : P.Reg (δ z / z)) : P.Reg (δ (δ z) / z) := by
    have he : δ (δ z) / z = δ (δ z / z) + (δ z / z)^2 := by
      rw [δ.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [he]
    exact P.reg_add (reg rz) (P.reg_pow rz _)
  rw [show W δ x y / (x*y) = (δ x/x)*(δ (δ y)/y) - (δ y/y)*(δ (δ x)/x) by
    unfold W; field_simp]
  exact P.reg_sub (P.reg_mul rx (second y hy ry)) (P.reg_mul ry (second x hx rx))

private lemma omitCoordinate {P : Place F} {δ : Derivation K F F} {x y z : F}
    (reg : ∀ {w}, P.Reg w → P.Reg (δ w))
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (e : z = -1 - x - y)
    (rx : P.Reg (δ x / x)) (ry : P.Reg (δ y / y)) (rz : P.Reg (δ z / z))
    (i : Fin 4) : P.Reg (W δ x y * ![1,x,y,z] i / (x*y*z)) := by
  have a := pair reg hx hy rx ry
  have b := pair reg hy hz ry rz
  have c := pair reg hz hx rz rx
  rw [show W δ y z = W δ x y by
    rw [e]; simp only [W, map_sub, map_neg, δ.map_one_eq_zero, map_zero]; ring] at b
  rw [show W δ z x = W δ x y by
    rw [e]; simp only [W, map_sub, map_neg, δ.map_one_eq_zero, map_zero]; ring] at c
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
  · convert (P.reg_neg.mpr (P.reg_add (P.reg_add a b) c)) using 1
    field_simp
    rw [e]
    ring
  · convert b using 1; field_simp
  · convert c using 1; field_simp
  · convert a using 1; field_simp

variable [RiemannRochBounds] [IsCurve F]

private lemma logFrame (P : Place F) (x : Fin 4 → F) (hx : ∀ i, x i ≠ 0)
    (hx0 : x 0 = 1) (δ : Derivation K F F) (live : Live δ P) :
    ∃ t : F, t ≠ 0 ∧ P.ord t = reduced (marks_finite x).toFinset P ∧
      (∀ {z}, P.Reg z → P.Reg ((t • δ : Derivation K F F) z)) ∧
      ∀ i, P.Reg ((t • δ : Derivation K F F) (x i) / x i) := by
  classical
  rw [reduced_apply]
  split
  · obtain ⟨t,ht,ord⟩ := P.exists_ord_eq 1
    refine ⟨t, ht, ord, fun hz => P.reg_mul (show P.Reg t from ord.ge.trans' (by decide))
      (live.reg hz), fun i => (live.log_res ord (hx i)).1⟩
  · rename_i h
    rw [Set.Finite.mem_toFinset] at h
    refine ⟨1,one_ne_zero,P.ord_one, ?_⟩
    rw [one_smul]
    refine ⟨live.reg,fun i => ?_⟩
    have he : P.ord (x i) = P.ord (x 0) := by
      by_contra ne
      exact h ⟨i,0,ne⟩
    rw [hx0,P.ord_one] at he
    rw [div_eq_mul_inv]
    exact P.reg_mul (live.reg he.ge) (P.reg_inv_iff.mpr he.le)

variable (s : Curve)

public theorem wronskianBound (δ : Derivation K s.Fn s.Fn) (E : Divisor s.Fn)
    (hl : ∀ P : Place s.Fn, ∃ h : s.Fn, h ≠ 0 ∧ P.ord h = - E P ∧ Live (h • δ) P)
    (hw : W δ (s.χ 0) (s.χ 1) ≠ 0) : (s.m : ℤ) ≤ 3 * (s.r - deg E) := by
  let w := W δ (s.χ 0) (s.χ 1)
  let d := s.f 1 * s.f 2 * s.f 3
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (s.f_ne_zero _) (s.f_ne_zero _)) (s.f_ne_zero _)
  let B := reduced (marks_finite s.f).toFinset
  have bound : lineDiv s.f ≤ divs w - divs d + (3 : ℕ) • (B - E) := by
    intro P
    obtain ⟨i, hi⟩ := exists_neg_ord_eq_lineDiv s.f P
    obtain ⟨h, hn, ho, live⟩ := hl P
    obtain ⟨t, tn, to', reg, log⟩ := logFrame P s.f s.f_ne_zero rfl _ live
    have a : P.Reg (W (t • h • δ) (s.χ 0) (s.χ 1) * s.f i / d) :=
      omitCoordinate reg (s.f_ne_zero 1) (s.f_ne_zero 2) (s.f_ne_zero 3) rfl
        (log 1) (log 2) (log 3) i
    rw [changeField,changeField] at a
    have ne := mul_ne_zero (pow_ne_zero 3 hn) hw
    have ne' := mul_ne_zero (pow_ne_zero 3 tn) ne
    rw [P.reg_div_iff (mul_ne_zero ne' (s.f_ne_zero i)) hd, P.ord_mul ne' (s.f_ne_zero i),
      P.ord_mul (pow_ne_zero 3 tn) ne, P.ord_mul (pow_ne_zero 3 hn) hw,
      P.ord_pow, P.ord_pow, ho, to'] at a
    rw [← hi]
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul,
      divs_apply, B, w]
    omega
  have h := deg_mono bound
  rw [s.deg_lineDiv, map_add, map_sub, deg_divs,deg_divs,map_nsmul,map_sub, nsmul_eq_mul,
    show deg B = s.r by rw [Curve.r, Set.ncard_eq_toFinset_card _ (marks_finite _), deg_reduced]] at h
  simpa using h

end
end BrowkinBrzezinskiN4.Geometry
