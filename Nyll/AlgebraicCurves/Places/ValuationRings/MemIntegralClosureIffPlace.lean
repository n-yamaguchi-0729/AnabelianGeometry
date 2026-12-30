/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveIffTranscendentalFiniteDimensional
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.IsPrincipalIdealRing

import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Vanishing.ResidueFunctionIntegral

/-! # The integral closure as an intersection of place valuation rings -/

@[expose] public section

universe u v

open AlgebraicCurve

/-- The integral closure consists of the elements regular at all places containing the base. -/
theorem AlgebraicCurve.mem_integralClosure_iff_forall_place
    {k : Type u} [Field k] [PerfectField k] {K : Type v} [Field K] [Algebra k K]
    [IsCurveOver k K] [Algebra.EssFiniteType k K]
    (R : Subalgebra k K) (f : K) :
    f ∈ integralClosure R K ↔
      ∀ v : Place k K, (R : Set K) ⊆ v.toValuationSubring → f ∈ v.toValuationSubring := by
  constructor
  · intro hf w hw
    let i : R →+* w.toValuationSubring := R.val.toRingHom.codRestrict _ (fun a => hw a.property)
    let : Algebra R w.toValuationSubring := i.toAlgebra
    let : IsScalarTower R w.toValuationSubring K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact LocalSubring.mem_of_isMax_of_isIntegral w.toValuationSubring.isMax_toLocalSubring
      ((show IsIntegral R f from hf).tower_top (A := w.toValuationSubring))
  · intro h
    refine AlgebraicGeometry.isIntegralElem_of_forall_valuationSubring
      (algebraMap R K) fun V hV => ?_
    by_cases htop : V = ⊤
    · exact htop ▸ ValuationSubring.mem_top f
    have hRV : (R : Set K) ⊆ V := fun a ha => hV ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨t, -, hfd, -⟩ :=
      (AlgebraicCurve.isCurveOver_iff_exists_transcendental_finiteDimensional (K := k) (F := K)).mp
        inferInstance
    let _ := hfd
    obtain ⟨w, rfl⟩ := Place.exists_of_valuationSubring_of_finiteDimensional t V
      (fun a => hRV (R.algebraMap_mem a)) htop
    exact h w hRV
