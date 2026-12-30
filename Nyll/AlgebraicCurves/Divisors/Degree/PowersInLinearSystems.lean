/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveFiniteDimensionalAdjoinSimple
public import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental

/-! # Powers of rational functions in a linear system -/

public section

universe u

open IntermediateField

namespace AlgebraicCurve

open Divisor

variable {K : Type u} {F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]

private theorem order_bound {D : Divisor K F} {y : F} (hy : y ≠ 0)
    (hm : y ∈ LSpace D) (v : Place K F) : D v + v.ord y ≤ degree D := by
  classical
  let E := D + divOf y
  have he (w : Place K F) : 0 ≤ E w := by
    have h := (mem_lSpace_iff_ord.mp hm).resolve_left hy w
    rw [show E = D + divOf y from rfl, add_apply, divOf_coeff]
    omega
  have hl : Finsupp.single v (E v) ≤ E := by
    apply Finsupp.le_def.mpr
    intro w
    by_cases hw : w = v
    · rw [hw, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hw]
    exact he w
  have h := degree_nonneg_of_nonneg (D := E - Finsupp.single v (E v)) (sub_nonneg.mpr hl)
  rw [map_sub, degree_single, sub_nonneg] at h
  have : Module.Finite K v.ResidueField := IsCurveOver.finiteResidue v
  have hv : 0 < v.deg := Module.finrank_pos (R := K) (M := v.ResidueField)
  have he' : E v ≤ degree E :=
    (le_mul_of_one_le_right (he v) (show (1 : ℤ) ≤ v.deg by omega)).trans h
  rwa [show E = D + divOf y from rfl, add_apply, divOf_coeff, map_add, degree_divOf,
    add_zero] at he'

/-- If a quotient of sections equals the n-th power of a nonconstant
function, the degree of the divisor bounds n. -/
theorem power_le_degree_of_mem_lSpace [Algebra.EssFiniteType K F]
    {D : Divisor K F} {z y : F} {n : ℕ} (hz : Transcendental K z)
    (hy : y ≠ 0) (hm : y ∈ LSpace D) (hp : z ^ n * y ∈ LSpace D) :
    (n : ℤ) ≤ degree D := by
  have := IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType hz
  obtain ⟨v, hv⟩ := Place.exists_ord_neg_of_transcendental_of_finiteDimensional z hz
  have hn := pow_ne_zero n hz.ne_zero
  have hh := (mem_lSpace_iff_ord.mp hp).resolve_left (mul_ne_zero hn hy) v
  rw [v.ord_mul hn hy, ← zpow_natCast, v.ord_zpow] at hh
  have h := mul_le_mul_of_nonneg_left (show v.ord z ≤ -1 by omega) (Int.natCast_nonneg n)
  rw [mul_neg_one] at h
  have := order_bound hy hm v
  omega

/-- A finite set of functions satisfies a common bound on its poles. -/
theorem exists_lSpace_containing_finset (K : Type*) [Field K] [Algebra K F]
    [HasPrincipalDivisors K F] (s : Finset F) :
    ∃ D : Divisor K F, ∀ a ∈ s, a ∈ LSpace D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a s _ ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨(-divOf a) ⊔ D, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · apply lSpace_mono le_sup_left
      apply mem_lSpace_iff_ord.mpr
      exact Or.inr fun v ↦ by rw [neg_apply, neg_neg, divOf_coeff]
    exact lSpace_mono le_sup_right (hD b hb)

end AlgebraicCurve
