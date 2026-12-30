module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality

/-! # Naturality on the absolute generic representatives of the same cover lift -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Inertia

universe u

/-- Transporting the target equality agrees with its canonical fiber isomorphism. -/
theorem pointedGroupMap_eq_conj_of_equal_point
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : Y ⟶ X) (y : Spec (.of Ω) ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (h : y ≫ f = x) (g : π₁ᵉᵗ(y)) :
    pointedFundamentalGroupHom f y x h g =
      continuousConjAut (eqToIso (congrArg fiber h)) (fundamentalGroupHom f y g) := by
  subst x
  rfl

/-- If the selected ambient embeddings commute, the two literal generic
points form the original pointed square. -/
theorem genericExtensionMorphism_comp_of_ambientMap
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (hf : DenseRange f)
    (Ω : Type u) [Field Ω] [Algebra X.functionField Ω] [Algebra Y.functionField Ω]
    (hΩ : (algebraMap Y.functionField Ω).comp (f.denseFieldMap hf) =
      algebraMap X.functionField Ω) :
    Y.genericExtensionMorphism Ω ≫ f = X.genericExtensionMorphism Ω := by
  change (Spec.map (CommRingCat.ofHom (algebraMap Y.functionField Ω)) ≫
      Y.fromSpecStalk (genericPoint Y)) ≫ f =
    Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫ X.fromSpecStalk (genericPoint X)
  rw [Category.assoc, ← Spec_functionFieldMap_fromSpecStalk f hf,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hΩ]

/-- The exact equality of the original generic points also recovers the
commuting square of their actual ambient field embeddings. -/
theorem ambientMap_comp_of_genericExtensionMorphism
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (hf : DenseRange f) (Ω : Type u) [Field Ω]
    [Algebra X.functionField Ω] [Algebra Y.functionField Ω]
    (h : Y.genericExtensionMorphism Ω ≫ f = X.genericExtensionMorphism Ω) :
    (algebraMap Y.functionField Ω).comp (f.denseFieldMap hf) = algebraMap X.functionField Ω := by
  have hs : CommRingCat.ofHom
        ((algebraMap Y.functionField Ω).comp (f.denseFieldMap hf)) =
      CommRingCat.ofHom (algebraMap X.functionField Ω) := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      Spec_functionFieldMap_fromSpecStalk f hf, ← Category.assoc]
    exact h
  exact congrArg CommRingCat.Hom.hom hs

/-- The actual geometric generic representative maps to scalar restriction
in the actual arithmetic generic group, at the same selected fiber lifts. -/
theorem absoluteGenericGaloisToFundamentalGroup_pointed_naturality
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra X.functionField Y.functionField]
    [Algebra X.functionField Ω] [Algebra Y.functionField Ω]
    [IsScalarTower X.functionField Y.functionField Ω]
    [IsSepClosure X.functionField Ω] [IsSepClosure Y.functionField Ω]
    (h : Y.genericExtensionMorphism Ω ≫ f = X.genericExtensionMorphism Ω)
    (σ : Gal(Ω/Y.functionField)) :
    pointedFundamentalGroupHom f (Y.genericExtensionMorphism Ω) (X.genericExtensionMorphism Ω) h
        (absoluteGenericGaloisToFundamentalGroup Y Ω σ) =
      absoluteGenericGaloisToFundamentalGroup X Ω (σ.restrictScalars X.functionField) := by
  rw [absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom,
    absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom,
    pointedGroupMap_eq_conj_of_equal_point]
  exact fieldSourceAbsoluteGaloisHom_naturality X.functionField Y.functionField Ω f
    (Y.fromSpecStalk (genericPoint Y)) (X.fromSpecStalk (genericPoint X)) h σ

end EtaleFundamentalGroups.Inertia
