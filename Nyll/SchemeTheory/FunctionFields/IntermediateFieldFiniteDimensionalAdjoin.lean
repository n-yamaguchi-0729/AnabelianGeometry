/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Finite dimension after descent of constants -/

open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

public theorem IntermediateField.independentOverGeneratedField
    {K M ι : Type*} [Field K] [Field M] [Algebra K M]
    (t : M) (v : ι → M)
    (hv : LinearIndependent K (fun q : ℕ × ι => t ^ q.1 * v q.2)) :
    LinearIndependent K⟮t⟯ v := by
  classical
  apply (LinearIndependent.iff_fractionRing (Algebra.adjoin K {t}) K⟮t⟯).mp
  apply linearIndependent_iff'.mpr
  intro s c relation i hi
  let values : ℕ × ι → M := fun q => if q.2 = i then t ^ q.1 else 0
  let b := Module.Basis.span hv
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (b.constr K values)
  have onPowers (n : ℕ) (j : ι) : π (t ^ n * v j) = if j = i then t ^ n else 0 := by
    have h := LinearMap.congr_fun hπ (b (n, j))
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis] at h
    change π (Module.Basis.span hv (n, j) : M) = values (n, j) at h
    rw [Module.Basis.coe_span_apply] at h
    exact h
  have onCoeffs (j : ι) : π (c j • v j) = if j = i then (c j : M) else 0 := by
    have mem : (c j : M) ∈ (aeval t : K[X] →ₐ[K] M).range :=
      (le_of_eq (Algebra.adjoin_singleton_eq_range_aeval K t)) (c j).property
    obtain ⟨P, hP⟩ := mem
    change π ((c j : M) * v j) = _
    change aeval t P = (c j : M) at hP
    rw [← hP, aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree), Finset.sum_mul, map_sum]
    by_cases h : j = i
    · simp only [smul_mul_assoc, map_smul, onPowers, ite_eq_left h]
    · simp only [smul_mul_assoc, map_smul, onPowers, ite_eq_right h,
        smul_zero, Finset.sum_const_zero]
  have image := congrArg π relation
  rw [map_sum, map_zero] at image
  apply Subtype.ext
  simpa only [onCoeffs, Finset.sum_ite_eq', ite_eq_left hi] using! image

private theorem transportIndependent
    {K L E F ι : Type*} [Field K] [Field L] [Field E] [Field F]
    [Algebra K E] [Algebra L F] [Algebra E F]
    (h : ∀ (n : ℕ) (b : Fin n → E), LinearIndependent K b →
      LinearIndependent L (fun i => algebraMap E F (b i)))
    (v : ι → E) (hv : LinearIndependent K v) :
    LinearIndependent L (fun i => algebraMap E F (v i)) := by
  classical
  apply linearIndependent_iff_linearIndepOn_finset.mpr
  intro s
  let e := Fintype.equivFin s
  have restricted := hv.comp (fun j : s => (j : ι)) Subtype.val_injective
  have lifted := h _ _ (restricted.comp e.symm e.symm.injective)
  simpa only [LinearIndepOn, Function.comp_def, Equiv.symm_apply_apply] using!
    lifted.comp e e.injective

/-- Transport a basis together with all its parameter multiples. Finiteness
over the larger rational function field forces the index type to be finite. -/
public theorem IntermediateField.finiteDimensional_adjoin_of_linearDisjoint_of_transcendental
    {K₀ L F₀ F : Type*} [Field K₀] [Field L] [Field F₀] [Field F]
    [Algebra K₀ F₀] [Algebra L F] [Algebra F₀ F]
    (hld : ∀ (n : ℕ) (b : Fin n → F₀), LinearIndependent K₀ b →
      LinearIndependent L (fun i => algebraMap F₀ F (b i)))
    (x : F₀) (hx : Transcendental K₀ x)
    [FiniteDimensional (IntermediateField.adjoin L ({algebraMap F₀ F x} : Set F)) F] :
    FiniteDimensional (IntermediateField.adjoin K₀ ({x} : Set F₀)) F₀ := by
  let E := K₀⟮x⟯
  let t : E := ⟨x, IntermediateField.mem_adjoin_simple_self K₀ x⟩
  have ht : Transcendental K₀ t := fun h => hx (IsAlgebraic.algHom E.val h)
  have powers : LinearIndependent K₀ (fun n : ℕ => t ^ n) := by
    have h := (basisMonomials K₀).linearIndependent.map' (aeval t : K₀[X] →ₐ[K₀] E).toLinearMap
      (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
    simpa only [Function.comp_def, AlgHom.toLinearMap_apply, coe_basisMonomials,
      monomial_one_right_eq_X_pow, map_pow, aeval_X] using h
  let b := Module.Free.chooseBasis E F₀
  have products := linearIndependent_smul (R := K₀) (S := E) (A := F₀) powers b.linearIndependent
  have lifted := transportIndependent hld _ products
  have independent : LinearIndependent L⟮algebraMap F₀ F x⟯ (fun i => algebraMap F₀ F (b i)) := by
    apply independentOverGeneratedField
    simpa only [Algebra.smul_def, map_mul, map_pow,
      show algebraMap E F₀ t = x from rfl] using lifted
  let : Finite (Module.Free.ChooseBasisIndex E F₀) := independent.finite
  exact Module.Finite.of_basis b
