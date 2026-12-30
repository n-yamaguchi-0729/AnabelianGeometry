/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisSurjectivity
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure
public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-! # A native closure comparison inducing a prescribed scheme path -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale TopologicalSpace

namespace EtaleFundamentalGroups.Inertia

variable {U₁ U₂ : Scheme.{0}} [IsIntegral U₁] [IsIntegral U₂] (u : U₁ ≅ U₂)

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)

private theorem generic_path_autHom
    (s : fiber (η₁ ≫ u.hom) ≅ fiber η₂) (g : π₁ᵉᵗ(η₁)) :
    autHomOfCompIso (pullback u.hom) (pullbackFiberIso u.hom η₁ ≪≫ s) g =
      continuousConjAut s (fundamentalGroupHom u.hom η₁ g) := by
  change (pullbackFiberIso u.hom η₁ ≪≫ s).conjAut _ = _
  rw [Iso.trans_conjAut]
  rfl

private theorem exists_generic_path_closure_conjugator
    (s : fiber (η₁ ≫ u.hom) ≅ fiber η₂)
    (Φ : F₁ ≃+* F₂) (hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂)
    (a : Ω₁ ≃+* Ω₂)
    (ha : ∀ t, a (algebraMap F₁ Ω₁ t) = algebraMap F₂ Ω₂ (Φ t)) :
    ∃ δ : π₁ᵉᵗ(η₂), ∀ σ : Gal(Ω₁/F₁),
      absoluteGenericGaloisToFundamentalGroup U₂ Ω₂
          (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ) =
        δ * continuousConjAut s (fundamentalGroupHom u.hom η₁
          (absoluteGenericGaloisToFundamentalGroup U₁ Ω₁ σ)) * δ⁻¹ := by
  obtain ⟨δ, hδ⟩ := schemeIsoFieldSourceGroupEquiv_inner_of_comparison
    Φ a ha p₁ p₂ u hsource (pullbackFiberIso u.hom η₁ ≪≫ s)
  refine ⟨δ, ?_⟩
  intro σ
  let g := absoluteGenericGaloisToFundamentalGroup U₁ Ω₁ σ
  have ha₁ := DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U₁ Ω₁) σ
  have ha₂ := DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U₂ Ω₂)
      (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ)
  let δ' : π₁ᵉᵗ(η₂) := δ
  have h := (hδ g).trans
    (congrArg (fun z : π₁ᵉᵗ(η₂) => δ' * z * δ'⁻¹) (generic_path_autHom u s g))
  have hfield := schemeIsoFieldSourceGroupEquiv_galois Φ a ha p₁ p₂ u hsource σ
  exact ha₂.trans (hfield.symm.trans
    ((congrArg (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource) ha₁.symm).trans h))

/-- An arbitrary path comparing the generic fibers of a scheme isomorphism
is realized on the original fundamental groups by a choice of extension of
the same function-field isomorphism to their separable closures. -/
theorem exists_pointedScheme_nativeClosure
    [IsNormalIntegral U₂] (s : fiber (η₁ ≫ u.hom) ≅ fiber η₂) :
    ∃ (Φ : F₁ ≃+* F₂) (a : Ω₁ ≃+* Ω₂)
      (ha : ∀ t, a (algebraMap F₁ Ω₁ t) = algebraMap F₂ Ω₂ (Φ t)),
      (p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂) ∧
      ∀ σ : Gal(Ω₁/F₁), continuousConjAut s (fundamentalGroupHom u.hom η₁
          (absoluteGenericGaloisToFundamentalGroup U₁ Ω₁ σ)) =
        absoluteGenericGaloisToFundamentalGroup U₂ Ω₂
          (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ) := by
  let Φ := u.hom.functionFieldRingEquivOfIsOpenImmersion.symm
  have hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂ :=
    (Spec_functionFieldMap_fromSpecStalk u.hom u.hom.homeomorph.surjective.denseRange).symm
  let a := GaloisCohomology.suppliedFieldIsoClosureEquiv Φ Ω₁ Ω₂
  have ha := GaloisCohomology.suppliedFieldIsoClosureEquiv_algebraMap Φ Ω₁ Ω₂
  obtain ⟨δ, hδ⟩ := exists_generic_path_closure_conjugator u s Φ hsource a ha
  obtain ⟨τ, rfl⟩ := absoluteGenericGaloisToFundamentalGroup_surjective U₂ Ω₂ δ
  let b := a.trans (τ⁻¹).toRingEquiv
  have hb (t : F₁) : b (algebraMap F₁ Ω₁ t) = algebraMap F₂ Ω₂ (Φ t) :=
    (congrArg (⇑(τ⁻¹)) (ha t)).trans ((τ⁻¹).commutes (Φ t))
  refine ⟨Φ, b, hb, hsource, ?_⟩
  intro σ
  have heq : FunctionField.nativeFieldIsoGaloisEquiv Φ b hb σ =
      τ⁻¹ * FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ * τ := by
    apply AlgEquiv.ext
    intro t
    rw [FunctionField.nativeFieldIsoGaloisEquiv_apply]
    change τ⁻¹ (a (σ (a.symm (τ t)))) =
      τ⁻¹ (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ (τ t))
    rw [FunctionField.nativeFieldIsoGaloisEquiv_apply]
  rw [heq, map_mul, map_mul, map_inv, hδ]
  rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

end EtaleFundamentalGroups.Inertia
