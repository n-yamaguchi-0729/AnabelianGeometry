/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Mathlib.RingTheory.LocalRing.Module
public import Nyll.SchemeTheory.RingTheory.MumfordTruncation
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.CoherentBaseChangeTwoTermComplexProjectiveKer
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordBijectiveKerMapBaseChange
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.TensorProduct.RightExactness

import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverCechSectionsOfBaseChangeEquiv

/-! # Fibrewise surjectivity and projective cycles -/

@[expose] public section

open scoped TensorProduct

universe u

namespace TwoChartCech.Mumford

/-- Fibre surjectivity gives projectivity and arbitrary base change for the same Čech kernel. -/
theorem projective_ker_of_fibre_surjective
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {C0 C1 : Type u} [AddCommGroup C0] [Module A C0] [AddCommGroup C1] [Module A C1]
    [Module.Flat A C0] [Module.Flat A C1] (d : C0 →ₗ[A] C1)
    [Module.Finite A (LinearMap.ker d)] [Module.Finite A (C1 ⧸ LinearMap.range d)]
    (hH1 : ∀ (K : Type u) [Field K] [Algebra A K], Function.Surjective (d.baseChange K)) :
    Module.Projective A (LinearMap.ker d) ∧
      (∀ (A' : Type u) [CommRing A'] [Algebra A A'], Function.Bijective
        (TwoChartCech.kerBaseChangeHom d A')) ∧
      ∀ (K : Type u) [Field K] [Algebra A K],
        Module.finrank K (K ⊗[A] LinearMap.ker d) = Module.finrank K (LinearMap.ker (d.baseChange
          K)) := by
  have onto : Function.Surjective d := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.Quotient.subsingleton_iff.mp
    apply (Module.support_eq_empty_iff (R := A) (M := C1 ⧸ LinearMap.range d)).mp
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    let K := p.asIdeal.ResidueField
    have : Subsingleton ((K ⊗[A] C1) ⧸ LinearMap.range (d.baseChange K)) :=
      Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (hH1 K))
    exact (not_nontrivial_iff_subsingleton.mpr
      (d.cokernelBaseChangeEquiv K).toEquiv.symm.subsingleton)
        ((Module.mem_support_iff_nontrivial_residueField_tensorProduct p).mp hp)
  have row := LinearMap.exact_subtype_ker_map d
  have inc := (LinearMap.ker d).subtype_injective
  have : Module.Flat A (LinearMap.ker d) :=
    flat_of_flat_of_flat_quotient _ d inc row onto
  have : Module.FinitePresentation A (LinearMap.ker d) :=
    Module.finitePresentation_of_finite A _
  have universal (B : Type u) [CommRing B] [Algebra A B] :
      Function.Bijective (TwoChartCech.kerBaseChangeHom d B) := by
    have faithful : Function.Injective ((LinearMap.ker d).subtype.baseChange B) := by
      rw [LinearMap.baseChange_eq_lTensor]
      exact LinearMap.lTensor_injective_of_exact_of_flat d onto _ inc row B
    have exactB : Function.Exact ((LinearMap.ker d).subtype.baseChange B) (d.baseChange B) := by
      rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
      exact lTensor_exact B row onto
    refine ⟨fun _ _ h => faithful (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨x, hx⟩ := (exactB z.val).mp (LinearMap.mem_ker.mp z.property)
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨Module.Flat.projective_of_finitePresentation, universal,
    fun K _ _ => (LinearEquiv.ofBijective _ (universal K)).finrank_eq⟩

end TwoChartCech.Mumford
