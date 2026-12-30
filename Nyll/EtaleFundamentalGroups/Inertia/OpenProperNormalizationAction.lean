/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointAction
public import Nyll.EtaleFundamentalGroups.Normalization.UnramifiedGeometricInertia
public import Nyll.SchemeTheory.Normalization.OpenGenericExtension
public import Nyll.SchemeTheory.Normalization.SourceIso

/-! # Normalization actions on passing from an open to its compactification -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace EtaleFundamentalGroups.Inertia

universe u

private theorem normalization_equiv_of_eq
    {S X : Scheme.{u}} (f g : S ⟶ X) [QuasiCompact f] [QuasiSeparated f]
    [QuasiCompact g] [QuasiSeparated g] (h : f = g) :
    ∃ N : f.normalization ≃ g.normalization,
      (∀ z, g.fromNormalization (N z) = f.fromNormalization z) ∧
      ∀ (r : S ⟶ S) (hf : r ≫ f = f) (hg : r ≫ g = g) (z : f.normalization),
        N (Scheme.Hom.normalizationSourceMap f f r hf z) =
          Scheme.Hom.normalizationSourceMap g g r hg (N z) := by
  subst g
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ _ _ _ => rfl⟩

/-- An open immersion identifies the two generic fields. The same supplied
closure therefore remains a separable closure of the ambient function field. -/
theorem openImmersion_isSepClosure
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] (Ω : Type u) [Field Ω]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] :
    let e := j.functionFieldRingEquivOfIsOpenImmersion
    let _ : Algebra X.functionField Ω :=
      ((algebraMap U.functionField Ω).comp e.toRingHom).toAlgebra
    IsSepClosure X.functionField Ω := by
  intro e extension
  have h : (algebraMap X.functionField Ω).comp e.symm.toRingHom =
      (RingEquiv.refl Ω).toRingHom.comp (algebraMap U.functionField Ω) := by
    ext a
    change algebraMap U.functionField Ω (e (e.symm a)) = algebraMap U.functionField Ω a
    rw [e.apply_symm_apply]
  exact ⟨IsSepClosure.sep_closed U.functionField,
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl Ω) h⟩

/-- The absolute normalization over the ambient curve is unchanged by using
the open generic point. Its action changes by literal scalar restriction. -/
theorem exists_openProper_normalization_action
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] (Ω : Type u) [Field Ω]
    [Algebra X.functionField U.functionField] [Algebra X.functionField Ω]
    [Algebra U.functionField Ω] [IsScalarTower X.functionField U.functionField Ω]
    (h : U.genericExtensionMorphism Ω ≫ j = X.genericExtensionMorphism Ω) :
    let _ := openGenericNormalizationPointAction j Ω
    let _ := openGenericNormalizationPointAction (𝟙 X) Ω
    let f := U.genericExtensionMorphism Ω ≫ j
    let g := X.genericExtensionMorphism Ω ≫ 𝟙 X
    ∃ N : f.normalization ≃ g.normalization,
      (∀ z, g.fromNormalization (N z) = f.fromNormalization z) ∧
      ∀ (σ : Gal(Ω/U.functionField)) (z : f.normalization),
        N (σ • z) = σ.restrictScalars X.functionField • N z := by
  intro action action' f g
  obtain ⟨N, hN, hmap⟩ := normalization_equiv_of_eq f g (h.trans (Category.comp_id _).symm)
  refine ⟨N, hN, ?_⟩
  intro σ z
  let r := Spec.map (CommRingCat.ofHom (σ⁻¹).toRingHom)
  have hf : r ≫ f = f := by
    dsimp only [f, r]
    rw [← Category.assoc, genericExtensionMorphism_specMap_algEquiv]
  have hg : r ≫ g = g := by
    change Spec.map (CommRingCat.ofHom ((σ.restrictScalars X.functionField)⁻¹).toRingHom) ≫
        (X.genericExtensionMorphism Ω ≫ 𝟙 X) = _
    rw [← Category.assoc, genericExtensionMorphism_specMap_algEquiv]
  exact hmap r hf hg z

end EtaleFundamentalGroups.Inertia
