/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AlgebraTower
public import Nyll.AlgebraicCurves.Divisors.Degree.PoleDivisorTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds

/-! # A pole bound from products with a field basis -/

@[expose] public section

namespace AlgebraicCurve.Divisor

private theorem bound_of_products {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (B D : Divisor K F) (effective : 0 ≤ D) (n : ℕ)
    (count : (ell B + 1) * n ≤ ell (B + (ell B + 1) • D)) : (n : ℤ) ≤ degree D := by
  let m := ell B + 1
  let A := B + m • D
  have inc : B ≤ A := by
    intro v
    change B v ≤ (B + m • D) v
    rw [add_apply, _root_.smul_apply, nsmul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg m) (effective v))
  have : FiniteDimensional K ↥(LSpace A) := finiteDimensional_lSpace A
  have upper := ell_sub_ell_le_degree_sub_degree inc
  change (ell A : ℤ) - ell B ≤ degree (B + m • D) - degree B at upper
  rw [map_add, map_nsmul, nsmul_eq_mul] at upper
  have low : (m : ℤ) * n ≤ ell A := by exact_mod_cast count
  change (n : ℤ) ≤ degree D
  by_contra bad
  have deficit : degree D + 1 ≤ (n : ℤ) := by omega
  have step := mul_le_mul_of_nonneg_left deficit (Int.natCast_nonneg m)
  rw [mul_add, mul_one] at step
  have length : (m : ℤ) = ell B + (1 : ℤ) := by rw [show m = ell B + 1 from rfl, Nat.cast_add,
    Nat.cast_one]
  omega

/-- The fixed poles of a basis cost at most the dimension of its Riemann space.
Taking one more power than that dimension makes any positive integer deficit impossible. -/
theorem finrank_adjoin_le_degree_of_eq_max_neg_ord
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    (Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F : ℤ) ≤ Divisor.degree D := by
  classical
  let E := IntermediateField.adjoin K ({x} : Set F)
  let t : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  let n := Module.finrank E F
  let b := Module.finBasis E F
  let B : Divisor K F := ∑ i : Fin n, polePart K (b i)
  let m := ell B + 1
  let A := B + m • D
  have effective : 0 ≤ D := fun v => by
    change 0 ≤ D v
    rw [hD]
    exact le_max_left _ _
  have fixed (i : Fin n) (v : Place K F) : -v.ord (b i) ≤ B v := by
    have inc : polePart K (b i) ≤ B := Finset.single_le_sum
      (f := fun j : Fin n => polePart K (b j))
      (fun j _ (w : Place K F) => show 0 ≤ max 0 (-w.ord (b j)) from le_max_left _ _)
      (Finset.mem_univ i)
    exact (le_max_right 0 _).trans (inc v)
  have independent : LinearIndependent K (fun j : Fin m => t ^ j.val) := by
    have ht : Transcendental K t := fun alg => hx alg.algebraMap
    exact (linearIndependent_pow_of_transcendental ht).comp Fin.val Fin.val_injective
  let prod := fun j : Fin m × Fin n => x ^ j.1.val * b j.2
  have free : LinearIndependent K prod :=
    by
      simpa only [IntermediateField.smul_def, IntermediateField.coe_pow, smul_eq_mul] using
        linearIndependent_smul (S := E) independent b.linearIndependent
  have bounded (j : Fin m × Fin n) : prod j ∈ LSpace A := by
    apply mem_lSpace_iff_ord.mpr
    refine Or.inr fun v => ?_
    have lower : -v.ord x ≤ D v := (le_max_right _ _).trans_eq (hD v).symm
    have bound := (mul_le_mul_of_nonneg_left lower (Int.natCast_nonneg j.1.val)).trans
      (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr j.1.isLt.le) (show 0 ≤ D v from effective v))
    have hx0 : x ≠ 0 := fun eq => hx (eq.symm ▸ isAlgebraic_zero)
    change -(B + m • D) v ≤ v.ord (x ^ j.1.val * b j.2)
    rw [v.ord_mul (pow_ne_zero _ hx0) (b.ne_zero j.2), ← zpow_natCast, v.ord_zpow,
      add_apply, _root_.smul_apply, nsmul_eq_mul]
    rw [mul_neg] at bound
    have := fixed j.2 v
    omega
  have finite : FiniteDimensional K ↥(LSpace A) := finiteDimensional_lSpace A
  have inside : LinearIndependent K (fun j => (⟨prod j, bounded j⟩ : ↥(LSpace A))) :=
    LinearIndependent.of_comp (LSpace A).subtype free
  have count : m * n ≤ ell A := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using inside.fintype_card_le_finrank
  exact bound_of_products B D effective n count

end AlgebraicCurve.Divisor
