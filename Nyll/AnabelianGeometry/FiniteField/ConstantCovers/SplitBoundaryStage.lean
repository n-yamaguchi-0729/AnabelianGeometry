/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantClosure
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective

/-! # A finite constant extension splitting both boundaries -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open scoped BigOperators

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsIntegral X₁] [IsIntegral C₂] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂]

/-- Both original boundaries split over an actual finite constant field
beyond any prescribed finite constants. No rational boundary is assumed. -/
theorem exists_native_boundarySplitConstantStage
    (E : IntermediateField k κ) [FiniteDimensional k E] :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∃ (F : IntermediateField k κ) (hF : FiniteDimensional k F),
      have _ : FiniteDimensional k F := hF
      E ≤ F ∧
        (∀ v : Place k X₁.functionField, v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ →
          v.deg ∣ Module.finrank k F) ∧
        (∀ v : Place k X₂.functionField, v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ →
          v.deg ∣ Module.finrank k F) := by
  intro originalCoefficient₁ originalCoefficient₂
  classical
  let : SmoothOfRelativeDimension 1 (j₁ ≫ c₁) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j₁ ≫ c₁))
  let : SmoothOfRelativeDimension 1 (j₂ ≫ c₂) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j₂ ≫ c₂))
  let : IsDominant (X₁.fromSpecStalk (genericPoint X₁)) :=
    AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint X₁
  let : IsDominant (X₂.fromSpecStalk (genericPoint X₂)) :=
    AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint X₂
  have : IsCurveOver k X₁.functionField :=
    CurveModel.genericFieldSource_isCurveOver (j₁ ≫ c₁)
      (X₁.fromSpecStalk (genericPoint X₁)) (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  have : IsCurveOver k X₂.functionField :=
    CurveModel.genericFieldSource_isCurveOver (j₂ ≫ c₂)
      (X₂.fromSpecStalk (genericPoint X₂)) (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂))
  let D₁ := (Inertia.openSourceBoundaryModulus c₁ j₁).support
  let D₂ := (Inertia.openSourceBoundaryModulus c₂ j₂).support
  let d₁ := ∏ v ∈ D₁, v.deg
  let d₂ := ∏ v ∈ D₂, v.deg
  have hd₁ : 0 < d₁ := Finset.prod_pos (fun v _ => by
    have : Module.Finite k v.ResidueField := IsCurveOver.finiteResidue v
    exact Module.finrank_pos)
  have hd₂ : 0 < d₂ := Finset.prod_pos (fun v _ => by
    have : Module.Finite k v.ResidueField := IsCurveOver.finiteResidue v
    exact Module.finrank_pos)
  let n := Module.finrank k E * (d₁ * d₂)
  have hn : 0 < n := Nat.mul_pos (Module.finrank_pos (R := k) (M := E))
    (Nat.mul_pos hd₁ hd₂)
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let F := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
  refine ⟨F, inferInstance, ?_⟩
  intro finiteF
  refine ⟨FunctionField.le_finiteConstantsInClosure_of_finrank_dvd
    k κ E n ⟨d₁ * d₂, rfl⟩, ?_, ?_⟩
  · intro v hv
    have hvD : v ∈ D₁ := Finsupp.mem_support_iff.mpr fun hz =>
      (Inertia.openSourceBoundaryModulus_eq_zero_iff c₁ j₁ v).mp hz hv
    have hvd : v.deg ∣ d₁ := Finset.dvd_prod_of_mem
      (fun P : Place k X₁.functionField => P.deg) hvD
    rw [FunctionField.finrank_finiteConstantsInClosure]
    exact hvd.trans ((dvd_mul_right d₁ d₂).trans (dvd_mul_left (d₁ * d₂) _))
  · intro v hv
    have hvD : v ∈ D₂ := Finsupp.mem_support_iff.mpr fun hz =>
      (Inertia.openSourceBoundaryModulus_eq_zero_iff c₂ j₂ v).mp hz hv
    have hvd : v.deg ∣ d₂ := Finset.dvd_prod_of_mem
      (fun P : Place k X₂.functionField => P.deg) hvD
    rw [FunctionField.finrank_finiteConstantsInClosure]
    exact hvd.trans ((dvd_mul_left d₂ d₁).trans (dvd_mul_left (d₁ * d₂) _))

end EtaleFundamentalGroups.Tame
