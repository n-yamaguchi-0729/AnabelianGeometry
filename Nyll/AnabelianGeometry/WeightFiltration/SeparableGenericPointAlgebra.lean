/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MatchedGenericArithmeticCoefficient
public import Nyll.SchemeTheory.FunctionFields.IntegralGenericPointReflection
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldFunctoriality

/-! # The original separable ambient field at an integral generic lift -/

@[expose] public section

universe u

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory TopologicalSpace
open AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

/-- The original point over an integral morphism installs its literal
function-field embedding in the fixed separable ambient field. -/
theorem exists_separableGenericPointAlgebra_of_integral
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsIntegralHom f]
    {Ω : Type u} [Field Ω] [Algebra X.functionField Ω] [IsSepClosure X.functionField Ω]
    (y : Spec (.of Ω) ⟶ Y) (h : y ≫ f = X.genericExtensionMorphism Ω) :
    ∃ (hf : DenseRange f) (b : Y.functionField →+* Ω),
      let _A : Algebra Y.functionField Ω := b.toAlgebra
      let _B : Algebra X.functionField Y.functionField := (f.denseFieldMap hf).toAlgebra
      Y.genericExtensionMorphism Ω = y ∧
        IsScalarTower X.functionField Y.functionField Ω ∧ IsSepClosure Y.functionField Ω := by
  have hbase : f (y (IsLocalRing.closedPoint Ω)) = genericPoint X :=
    (congrArg (fun g : Spec (.of Ω) ⟶ X => g (IsLocalRing.closedPoint Ω)) h).trans
      (X.genericExtensionMorphism_apply_closedPoint Ω)
  have hy : y (IsLocalRing.closedPoint Ω) = genericPoint Y :=
    f.eq_genericPoint_of_isIntegralHom (y (IsLocalRing.closedPoint Ω)) hbase
  have hη : f (genericPoint Y) = genericPoint X :=
    (congrArg (fun t : Y => f t) hy).symm.trans hbase
  have hf : DenseRange f := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro z
    have hz : z ∈ closure ({genericPoint X} : Set X) := by
      rw [(genericPoint_spec X).def]
      exact Set.mem_univ z
    have hsubset : ({genericPoint X} : Set X) ⊆ Set.range f := by
      rintro _ rfl
      exact ⟨genericPoint Y, hη⟩
    exact closure_mono hsubset hz
  obtain ⟨b, hb⟩ := Y.exists_functionFieldMap_of_genericPoint y hy
  refine ⟨hf, b, ?_⟩
  intro _A _B
  have hY : Y.genericExtensionMorphism Ω = y := hb
  have hpoint : Y.genericExtensionMorphism Ω ≫ f = X.genericExtensionMorphism Ω :=
    (congrArg (fun q => q ≫ f) hY).trans h
  have hcomp := matchedGeneric_arithmeticFunctionFieldMap_eq f hf Ω hpoint
  let ht : IsScalarTower X.functionField Y.functionField Ω :=
    IsScalarTower.of_algebraMap_eq' hcomp.symm
  exact ⟨hY, ht, ⟨IsSepClosure.sep_closed X.functionField,
    Algebra.isSeparable_tower_top_of_isSeparable X.functionField Y.functionField Ω⟩⟩

/-- The literal coefficient coordinate of a generic extension point gives the
scalar tower for the structure-map algebra of its function field. -/
theorem genericExtensionMorphism_scalarTower_of_coefficient
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    {Y : Scheme.{u}} [IsIntegral Y] [Algebra Y.functionField Ω] (d : Y ⟶ Spec (.of K))
    (h : Y.genericExtensionMorphism Ω ≫ d = Spec.algebraMap K Ω) :
    let _A : Algebra K Y.functionField := (baseToFunctionField d).toAlgebra
    IsScalarTower K Y.functionField Ω := by
  intro _A
  have hcat : CommRingCat.ofHom
      ((algebraMap Y.functionField Ω).comp (baseToFunctionField d)) =
      CommRingCat.ofHom (algebraMap K Ω) := by
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← fromSpecStalk_genericPoint_comp_base d,
      ← Category.assoc]
    exact h
  exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hcat).symm

end AnabelianGeometry.WeightFiltration
