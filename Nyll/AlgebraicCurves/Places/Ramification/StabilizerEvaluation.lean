/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Places.Ramification.PlaceFiberCenterEquivariance
public import Nyll.AlgebraicCurves.Places.Evaluation.SemilinearEvaluation
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Rational places and the action of their stabilizers -/

public section

universe u

open AlgebraicCurve

namespace AlgebraicCurve.Place

attribute [local instance] galoisPlaceAction

variable {k : Type u} {F M : Type*} [Field k] [Field F] [Field M]
    [Algebra k F] [Algebra k M] [Algebra F M] [IsScalarTower k F M]
    {w : Place k M} {g : Gal(M/F)}

/-- Evaluation at a rational point is invariant under its stabilizer. -/
theorem evalAt_of_mem_stabilizer (hw : w.IsRational)
    (hg : g ∈ MulAction.stabilizer Gal(M/F) w) (x : M) : w.evalAt (g x) = w.evalAt x := by
  let σ := SemilinearAut.ofAlgAut (g.restrictScalars k)
  have he : σ • w = w := hg
  have hw' : (σ • w).IsRational := he.symm ▸ hw
  have h := evalAt_smul_smul_eq_baseAut_evalAt σ w hw hw' x
  rw [he] at h
  exact h

/-- The difference of a regular function and a distinct conjugate by
an element of the stabilizer vanishes at the point. -/
theorem ord_sub_pos_of_mem_stabilizer (hw : w.IsRational)
    (hg : g ∈ MulAction.stabilizer Gal(M/F) w) {x : M} (hx : 0 ≤ w.ord x)
    (hne : x - g x ≠ 0) : 0 < w.ord (x - g x) := by
  have he : g • w = w := hg
  have h : w.ord (g x) = w.ord x := by
    calc
      _ = (g • w).ord (g x) := congrArg (fun v : Place k M ↦ v.ord (g x)) he.symm
      _ = w.ord x := ord_smul (g.restrictScalars k) w x
  have ha := w.integral_iff_order.mpr hx
  have hb := w.integral_iff_order.mpr (h.symm ▸ hx : 0 ≤ w.ord (g x))
  apply (w.mem_maximalIdeal_iff_ord_pos hne (sub_mem ha hb)).mp
  apply (w.regularEvaluation_eq_zero hw _).mp
  change w.evalAt (x - g x) = 0
  rw [w.evalAt_sub_of_mem hw ha hb, evalAt_of_mem_stabilizer hw hg x, sub_self]

/-- A unit whose power is fixed by a place stabilizer is itself fixed,
provided the constants are algebraically closed. -/
theorem fixed_of_mem_stabilizer_of_pow [IsAlgClosed k] (hw : w.IsRational)
    (hg : g ∈ MulAction.stabilizer Gal(M/F) w) {x : M} (hx : x ≠ 0) (ho : w.ord x = 0)
    {n : ℕ} (hn : 0 < n) (hp : g x ^ n = x ^ n) : g x = x := by
  have hr : (g x / x) ^ n = 1 := by rw [div_pow, hp, div_self (pow_ne_zero _ hx)]
  have hi : IsIntegral k (g x / x) := IsIntegral.of_pow hn (by rw [hr]; exact isIntegral_one)
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one k _ <|
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  have he := ((eq_div_iff hx).mp ha).symm
  have h := evalAt_of_mem_stabilizer hw hg x
  rw [he, w.evalAt_mul hw (w.algebraMap_mem' a) (w.integral_iff_order.mpr ho.ge),
    w.evalAt_algebraMap] at h
  have h₁ := mul_right_cancel₀ (w.evalAt_ne_zero hw hx ho) (h.trans (one_mul _).symm)
  rw [he, h₁, map_one, one_mul]

end AlgebraicCurve.Place
