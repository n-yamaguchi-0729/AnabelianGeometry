/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality

/-! # The fiber path attached to an original field and separable closure square -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace AlgebraicGeometry.FiniteEtale

variable {U₁ U₂ : Scheme.{0}} [IsIntegral U₁] [IsIntegral U₂]
  (u : U₁ ≅ U₂)

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂

/-- The original field square and its lift induce a path with exactly the
same action on every element of the full fundamental group. -/
theorem exists_schemeIsoFieldSource_path
    (Φ : K₁ ≃+* K₂) (a : Ω₁ ≃+* Ω₂)
    (ha : ∀ t, a (algebraMap K₁ Ω₁ t) = algebraMap K₂ Ω₂ (Φ t))
    (hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂) :
    ∃ s : fiber (η₁ ≫ u.hom) ≅ fiber η₂, ∀ g : π₁ᵉᵗ(η₁),
      continuousConjAut s (fundamentalGroupHom u.hom η₁ g) =
        schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource g := by
  let t : pullback u.hom ⋙ fiber η₁ ≅ fiber η₂ :=
    schemeIsoFieldSourceFiberIso Φ a ha p₁ p₂ u hsource
  let s := (pullbackFiberIso u.hom η₁).symm ≪≫ t
  have hs : pullbackFiberIso u.hom η₁ ≪≫ s = t := by
    dsimp only [s]
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  refine ⟨s, ?_⟩
  intro g
  refine Eq.trans ?_ (schemeIsoFieldSourceGroupEquiv_eq_autHom Φ a ha p₁ p₂ u hsource g).symm
  change _ = autHomOfCompIso (pullback u.hom) t g
  rw [← hs]
  change _ = (pullbackFiberIso u.hom η₁ ≪≫ s).conjAut _
  exact (Iso.trans_conjAut (pullbackFiberIso u.hom η₁) s _).symm

end AlgebraicGeometry.FiniteEtale
