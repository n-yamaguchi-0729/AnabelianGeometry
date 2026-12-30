/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisSurjectivity
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.EtaleFundamentalGroups.Inertia.PointedSchemeGenericClosure

/-! # Realization of a given fiber comparison by the original field source -/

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

/-- A prescribed path is realized by a separable-closure comparison on every
fundamental group element. The induced field map retains the given scheme map. -/
theorem exists_pointedScheme_fieldSourceGroupEquiv
    [IsNormalIntegral U₁] [IsNormalIntegral U₂] (s : fiber (η₁ ≫ u.hom) ≅ fiber η₂) :
    ∃ (Φ : F₁ ≃+* F₂) (a : Ω₁ ≃+* Ω₂)
      (ha : ∀ t, a (algebraMap F₁ Ω₁ t) = algebraMap F₂ Ω₂ (Φ t))
      (hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂),
    ∀ g : π₁ᵉᵗ(η₁), schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource g =
      continuousConjAut s (fundamentalGroupHom u.hom η₁ g) := by
  obtain ⟨Φ, a, ha, hsource, h⟩ := exists_pointedScheme_nativeClosure u s
  refine ⟨Φ, a, ha, hsource, ?_⟩
  intro g
  obtain ⟨σ, rfl⟩ := absoluteGenericGaloisToFundamentalGroup_surjective U₁ Ω₁ g
  have hs := DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U₁ Ω₁) σ
  have ht := DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U₂ Ω₂)
    (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ)
  exact (congrArg (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource) hs).trans
    ((schemeIsoFieldSourceGroupEquiv_galois Φ a ha p₁ p₂ u hsource σ).trans
      (ht.symm.trans (h σ).symm))

end EtaleFundamentalGroups.Inertia
