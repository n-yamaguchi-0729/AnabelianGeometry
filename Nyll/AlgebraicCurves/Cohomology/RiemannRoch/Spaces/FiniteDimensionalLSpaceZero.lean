/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
import Nyll.AlgebraicCurves.Geometry.OneLeDeg

/-! # Finite dimensionality of the space of everywhere-regular functions -/

@[expose] public section

universe u v

open AlgebraicCurve

theorem AlgebraicCurve.finiteDimensional_lSpace_zero
    (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] [Nonempty (Place K F)] :
    FiniteDimensional K (LSpace (0 : Divisor K F)) := by
  classical
  have hmem (f : LSpace (0 : Divisor K F)) (w : Place K F) :
      (f : F) ∈ w.toValuationSubring := by
    apply w.mem_iff_adicValuation_le_one.mpr
    simpa only [zero_apply, WithZero.exp_zero] using (mem_lSpace_iff.mp f.property w)
  have hord (f : LSpace (0 : Divisor K F)) (hf : (f : F) ≠ 0) (w : Place K F) :
      w.ord (f : F) = 0 := by
    obtain ⟨D, hD, hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) (F := F) (f : F) hf
    have hnonneg (v : Place K F) : 0 ≤ D v := hD v ▸ v.ord_nonneg_of_mem (hmem f v)
    have hrem : 0 ≤ D - Finsupp.single w (D w) := by
      intro v
      rw [zero_apply, sub_apply]
      by_cases hv : v = w
      · subst v
        rw [Finsupp.single_eq_same, sub_self]
      · rw [Finsupp.single_eq_of_ne hv, sub_zero]
        exact hnonneg v
    have hdegree := Divisor.degree_nonneg_of_nonneg hrem
    rw [map_sub, hdeg, Divisor.degree_single, zero_sub] at hdegree
    have hw : (0 : ℤ) < w.deg := by
      exact_mod_cast (Nat.zero_lt_one.trans_le (one_le_deg w))
    rw [← hD w]
    exact le_antisymm (nonpos_of_mul_nonpos_left (neg_nonneg.mp hdegree) hw) (hnonneg w)
  obtain ⟨w⟩ := ‹Nonempty (Place K F)›
  let j : LSpace (0 : Divisor K F) →ₗ[K] w.toValuationSubring :=
    { toFun := fun f => ⟨f, hmem f w⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun a f => by
        apply Subtype.ext
        change (a • (f : F)) = _
        rw [Algebra.smul_def]
        rfl }
  let r : w.toValuationSubring →ₗ[K] w.ResidueField :=
    { toFun := IsLocalRing.residue w.toValuationSubring
      map_add' := map_add _
      map_smul' := fun a f => by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        rfl }
  have : Module.Finite K w.ResidueField := IsCurveOver.finiteResidue w
  apply FiniteDimensional.of_injective (r.comp j)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply Subtype.ext
  by_contra hf0
  have hunit : IsUnit (j f) := by
    apply (w.adicValuation_coe_eq_one_iff (j f)).mp
    change w.adicValuation (f : F) = 1
    rw [w.adicValuation_eq_exp_neg_ord hf0, hord f hf0 w, neg_zero, WithZero.exp_zero]
  exact ((IsLocalRing.residue w.toValuationSubring).isUnit_map hunit).ne_zero hf
