/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Coordinates
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# The monic equation for a polynomial fiber

The change of leading coefficient is a unit even over a non-field.
We will use the same equation for the finite étale presentation and for
extending a lift from the open curve to the affine line.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]

theorem polynomial_ne_zero {p : K[X]} (hp : p.natDegree ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hp natDegree_zero

/-- The normalized equation p(x) = t after extending coefficients along i. -/
def equation (i : K →+* R) (p : K[X]) (t : R) : R[X] :=
  C (i p.leadingCoeff⁻¹) * (p.map i - C t)

variable {p : K[X]} (hp : p.natDegree ≠ 0) (i : K →+* R) (t : R)

include hp

theorem leading_unit : IsUnit (i p.leadingCoeff⁻¹) :=
  (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr
    (polynomial_ne_zero hp)))).map i

theorem monic_equation [Nontrivial R] : (equation i p t).Monic := by
  have hd : (C t).degree < (p.map i).degree :=
    degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by
      rw [natDegree_map]
      exact Nat.pos_of_ne_zero hp))
  unfold Monic equation
  rw [leadingCoeff_C_mul_of_isUnit (leading_unit hp i), leadingCoeff_sub_of_degree_lt hd,
    leadingCoeff_map, ← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr
      (polynomial_ne_zero hp)), map_one]

theorem equation_root_iff (j : R →+* S) (x : S) :
    (equation i p t).eval₂ j x = 0 ↔ p.eval₂ (j.comp i) x = j t := by
  rw [equation, eval₂_mul, eval₂_C, ((leading_unit hp i).map j).mul_right_eq_zero,
    eval₂_sub, eval₂_map, eval₂_C, sub_eq_zero]

omit hp in
theorem derivative_equation (j : R →+* S) (x : S) :
    (equation i p t).derivative.eval₂ j x =
      j (i p.leadingCoeff⁻¹) * p.derivative.eval₂ (j.comp i) x := by
  rw [equation, derivative_C_mul, derivative_sub, derivative_C, sub_zero, derivative_map,
    eval₂_mul, eval₂_C, eval₂_map]

omit hp in
private theorem isUnit_prod_of_forall (f : K[X] →+* R) (l : Multiset K)
    (h : ∀ x ∈ l, IsUnit (f (X - C x))) :
    IsUnit (f (l.map fun x => X - C x).prod) := by
  induction l using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, map_one]
    exact isUnit_one
  | cons a l ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    exact (h a (Multiset.mem_cons_self ..)).mul
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))

omit hp in
/-- Every linear factor of the derivative becomes invertible after deleting
the inverse images of zero and one. -/
theorem derivative_unit [IsAlgClosed K] [CharZero K] (h : IsBelyiPolynomial p) :
    IsUnit (res p p.derivative) := by
  have hd := derivative_ne_zero.mpr h.1
  rw [(IsAlgClosed.splits p.derivative).eq_prod_roots, map_mul]
  refine ((isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hd)).map (constants p)).mul ?_
  apply isUnit_prod_of_forall
  intro x hx
  refine isUnit_of_dvd_unit (map_dvd (res p) (dvd_iff_isRoot.mpr ?_)) (invertible p)
  rw [IsRoot.def, eval_mul, eval_sub, eval_one]
  rcases h.critical x ((mem_roots hd).mp hx) with he | he
  · rw [he, zero_mul]
  · rw [he, sub_self, mul_zero]

end Nyll.ModuliOfCurves.Belyi
