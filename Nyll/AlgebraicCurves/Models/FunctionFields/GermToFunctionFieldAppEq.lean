/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Topology.Sober
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.CategoryTheory.Category.Basic

public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality

/-! # Recognizing a field map by the generic square -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicCurve.canonicalOfSquare {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : Y ⟶ X)
    (φ : X.functionField →+* Y.functionField)
    (comm : Y.fromSpecStalk (genericPoint Y) ≫ π =
      Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk (genericPoint X)) :
    ∃ h : DenseRange π, π.denseFieldMap h = φ := by
  have dense : DenseRange π := by
    apply (π.denseRange_iff_map_genericPoint_eq).mpr
    let y := IsLocalRing.closedPoint Y.functionField
    have hy : Y.fromSpecStalk (genericPoint Y) y = genericPoint Y :=
      Scheme.fromSpecStalk_closedPoint
    have hx : X.fromSpecStalk (genericPoint X) (Spec.map (CommRingCat.ofHom φ) y) =
        genericPoint X := by
      rw [show Spec.map (CommRingCat.ofHom φ) y = IsLocalRing.closedPoint X.functionField from
        Subsingleton.elim _ _]
      exact Scheme.fromSpecStalk_closedPoint
    rw [← hy]
    exact (congrArg (fun f : Spec Y.functionField ⟶ X => f y) comm).trans hx
  refine ⟨dense, ?_⟩
  have eq : CommRingCat.ofHom (π.denseFieldMap dense) = CommRingCat.ofHom φ :=
    Spec.map_injective ((cancel_mono (X.fromSpecStalk (genericPoint X))).mp
      ((EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk π dense).trans comm))
  exact congrArg CommRingCat.Hom.hom eq

namespace AlgebraicCurves.Models.Proofs.GermToFunctionField_app_eq_of_fromSpecStalk_comp_eq
namespace AlgebraicCurve.GlueAux

theorem comp_algebraMap_stalk_eq
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : Y ⟶ X)
    (φ : X.functionField →+* Y.functionField)
    (hφπ : Y.fromSpecStalk (genericPoint Y) ≫ π =
      Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk (genericPoint X))
    (y : Y) :
    φ.comp (algebraMap (X.presheaf.stalk (π y)) X.functionField) =
      (algebraMap (Y.presheaf.stalk y) Y.functionField).comp (π.stalkMap y).hom := by
  obtain ⟨h, rfl⟩ := _root_.AlgebraicCurve.canonicalOfSquare π φ hφπ
  exact RingHom.ext (π.functionFieldMap_algebraMap_stalk h y)

end AlgebraicCurve.GlueAux
end AlgebraicCurves.Models.Proofs.GermToFunctionField_app_eq_of_fromSpecStalk_comp_eq

theorem AlgebraicCurve.germToFunctionField_app_eq_of_fromSpecStalk_comp_eq
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : Y ⟶ X)
    (φ : X.functionField →+* Y.functionField)
    (hφπ : Y.fromSpecStalk (genericPoint Y) ≫ π =
      Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk (genericPoint X))
    (U : X.Opens) [Nonempty (U : Scheme.{u})] [Nonempty ((π ⁻¹ᵁ U : Y.Opens) : Scheme.{u})] (s :
      Γ(X, U)) :
    (Y.germToFunctionField (π ⁻¹ᵁ U)).hom (π.app U s) = φ ((X.germToFunctionField U).hom s) := by
  obtain ⟨h, rfl⟩ := _root_.AlgebraicCurve.canonicalOfSquare π φ hφπ
  exact (DFunLike.congr_fun (π.functionFieldMap_comp_germToFunctionField h U) s).symm
