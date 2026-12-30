/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore

/-! # Wild inertia on different generic field sources -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Inertia SchemeTheory

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] normalizationCommAlgGaloisAction

/-- For two isomorphic field sources of the original open curve, the same
normalization prime gives the same original wild image at their common point. -/
theorem actualNormalizationWild_map_fieldSource_of_scalarComparison
    {A F K Ω : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Field K] [Field Ω]
    [Algebra A F] [IsFractionRing A F] [Algebra A K] [IsFractionRing A K]
    [Algebra F K] [Algebra F Ω] [Algebra K Ω] [Algebra A Ω]
    [IsScalarTower F K Ω] [IsScalarTower A F Ω] [IsScalarTower A K Ω]
    [IsSepClosed Ω] [IsSepClosure F Ω] [IsSepClosure K Ω]
    (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
    (r : ℕ) [Fact r.Prime] [CharP (IsLocalRing.ResidueField A) r]
    (hf : Function.Surjective (algebraMap F K))
    {X : Scheme.{u}} [IsIntegral X] (p : Spec (.of F) ⟶ X) (q : Spec (.of K) ⟶ X)
    (h : (ξ K Ω ≫ q) ≫ 𝟙 X = ξ F Ω ≫ p) :
    let i := pointedFundamentalGroupHom (𝟙 X) (ξ K Ω ≫ q) (ξ F Ω ≫ p) h
    ((actualNormalizationWildSubgroup A K Ω Q).map
      ((fieldSourceAbsoluteGaloisHom K Ω q).toMonoidHom.comp
        (actualNormalizationInertiaInclusion A K Ω Q).hom')).map i.toMonoidHom =
      (actualNormalizationWildSubgroup A F Ω Q).map
        ((fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.comp
          (actualNormalizationInertiaInclusion A F Ω Q).hom') := by
  intro i
  let W := normalizationCommAlgCat A Ω
  let P := fieldSourceAbsoluteGaloisHom F Ω p
  let R := fieldSourceAbsoluteGaloisHom K Ω q
  let f : (actualNormalizationInertiaGroup A F Ω Q).carrier →ₜ* π₁ᵉᵗ(ξ F Ω ≫ p) :=
    { toMonoidHom := P.toMonoidHom.comp (actualNormalizationInertiaInclusion A F Ω Q).hom'
      continuous_toFun := P.continuous.comp continuous_subtypeVal }
  let g : (actualNormalizationInertiaGroup A K Ω Q).carrier →ₜ* π₁ᵉᵗ(ξ K Ω ≫ q) :=
    { toMonoidHom := R.toMonoidHom.comp (actualNormalizationInertiaInclusion A K Ω Q).hom'
      continuous_toFun := R.continuous.comp continuous_subtypeVal }
  have hsame (σ : Gal(Ω/K)) (z : W) :
      (σ.restrictScalars F) • z = σ • z := by
    apply Subtype.ext
    calc
      _ = (σ.restrictScalars F) (z : integralClosure A Ω).val :=
        (DFunLike.congr_fun (normalizationCommAlg_action_comp_inclusion A F Ω
          (σ.restrictScalars F)) z).symm
      _ = σ (z : integralClosure A Ω).val := rfl
      _ = _ := DFunLike.congr_fun (normalizationCommAlg_action_comp_inclusion A K Ω σ) z
  have hI (σ : Gal(Ω/K)) :
      σ.restrictScalars F ∈ Q.inertia Gal(Ω/F) ↔ σ ∈ Q.inertia Gal(Ω/K) := by
    change (∀ z : W, (σ.restrictScalars F) • z - z ∈ Q) ↔ (∀ z : W, σ • z - z ∈ Q)
    exact ⟨fun h z => hsame σ z ▸ h z, fun h z => (hsame σ z).symm ▸ h z⟩
  have hpointed {x y : Spec (.of Ω) ⟶ X} (hxy : x ≫ 𝟙 X = y) (z : π₁ᵉᵗ(x)) :
      pointedFundamentalGroupHom (𝟙 X) x y hxy z =
        continuousConjAut (eqToIso (congrArg fiber hxy)) (fundamentalGroupHom (𝟙 X) x z) := by
    subst y
    rfl
  have hval (σ : Gal(Ω/K)) : i (R σ) = P (σ.restrictScalars F) := by
    change pointedFundamentalGroupHom (𝟙 X) (ξ K Ω ≫ q) (ξ F Ω ≫ p) h (R σ) = _
    rw [hpointed]
    exact fieldSourceAbsoluteGaloisHom_naturality F K Ω (𝟙 X) q p h σ
  have hRange : g.toMonoidHom.range.map i.toMonoidHom = f.toMonoidHom.range := by
    apply Subgroup.ext
    intro y
    constructor
    · rintro ⟨z, ⟨γ, rfl⟩, rfl⟩
      exact ⟨⟨γ.val.restrictScalars F, (hI γ.val).mpr γ.property⟩, (hval γ.val).symm⟩
    · rintro ⟨σ, rfl⟩
      let γ := AlgEquiv.extendScalarsHomOfSurjective (A := Ω) hf σ.val
      have hγ : γ.restrictScalars F = σ.val := by ext z; rfl
      have hγI : γ ∈ Q.inertia Gal(Ω/K) := (hI γ).mp (hγ.symm ▸ σ.property)
      exact ⟨g ⟨γ, hγI⟩, ⟨⟨γ, hγI⟩, rfl⟩, (hval γ).trans (congrArg P hγ)⟩
  exact actualNormalizationWildSubgroup_map_map_eq_of_inertiaRange_map
    A K Ω Q r A F Ω Q g f i hRange

end EtaleFundamentalGroups.Inertia
