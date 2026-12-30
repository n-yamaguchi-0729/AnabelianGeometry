/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisPointedSquare
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField

/-! # Generic closure paths for a finite étale map -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

universe u

/-- A finite étale map of integral curves supplies a comparison of their
chosen algebraic closures that agrees with the literal generic points. -/
theorem exists_finiteEtale_genericAmbientEquiv
    {X Y : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsIntegral Y]
    (v : Y ⟶ X) [IsFiniteEtale v]
    (Ω Λ : Type u) [Field Ω] [Field Λ]
    [Algebra X.functionField Ω] [Algebra Y.functionField Λ]
    [IsAlgClosure X.functionField Ω] [IsAlgClosure Y.functionField Λ] :
    ∃ a : Ω ≃+* Λ,
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ X.genericExtensionMorphism Ω =
        Y.genericExtensionMorphism Λ ≫ v := by
  let W := FiniteEtale.mk v
  let : ConnectedSpace W.left := inferInstanceAs (ConnectedSpace Y)
  let : IsConnected W := isConnected_of_connectedSpace_left W
  let : IsIntegral W.left := inferInstanceAs (IsIntegral Y)
  let : Algebra X.functionField Y.functionField := finiteEtaleFunctionFieldAlgebra W
  let : FiniteDimensional X.functionField Y.functionField :=
    finiteDimensional_functionField_of_finiteEtale_isConnected W
  let : Algebra X.functionField Λ :=
    ((algebraMap Y.functionField Λ).comp (algebraMap X.functionField Y.functionField)).toAlgebra
  let : IsScalarTower X.functionField Y.functionField Λ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure X.functionField Λ := ⟨
    IsAlgClosure.isAlgClosed Y.functionField,
    Algebra.IsAlgebraic.trans X.functionField Y.functionField Λ⟩
  let a := IsAlgClosure.equiv X.functionField Ω Λ
  refine ⟨a.toRingEquiv, ?_⟩
  have ha : a.toRingHom.comp (algebraMap X.functionField Ω) = algebraMap X.functionField Λ :=
    RingHom.ext a.commutes
  have hpoint :
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ X.genericExtensionMorphism Ω =
        X.genericExtensionMorphism Λ := by
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
        X.fromSpecStalk (genericPoint X) = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ha]
    rfl
  exact hpoint.trans (Inertia.genericExtensionMorphism_comp_of_ambientMap
    v (finiteEtale_hom_denseRange_of_isConnected W) Λ (by
      have : IsDominant v := ⟨finiteEtale_hom_denseRange_of_isConnected W⟩
      rfl)).symm

end EtaleFundamentalGroups
