module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaCofinalAssembly
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryFamily
public import Nyll.AnabelianGeometry.WeightFiltration.TameTopGeometricChartAligned
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaIntrinsicComparison
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryCount

/-! # Reconstruction of the original cuspidal inertia groups -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open EtaleFundamentalGroups.Inertia SchemeTheory ProCGroups ProCGroups.ProC
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

private theorem subgroup_map_eq_iff_of_commuting_maps
    {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Group G₂] [Group H₁] [Group H₂]
    (e₁ : G₁ →* H₁) (e₂ : G₂ →* H₂) (he₂ : Function.Injective e₂)
    (f : G₁ →* G₂) (g : H₁ →* H₂) (hcomp : g.comp e₁ = e₂.comp f)
    (P : Subgroup G₁) (Q : Subgroup G₂) :
    (P.map e₁).map g = Q.map e₂ ↔ P.map f = Q := by
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map]
  exact (Subgroup.map_injective (f := e₂) he₂).eq_iff

private theorem existsUnique_equivariantEquiv_congr
    {Γ S T : Type} [Group Γ] [MulAction Γ S] [MulAction Γ T]
    {P Q : S → T → Prop} (hpq : ∀ s t, P s t ↔ Q s t)
    (h : ∃! e : S ≃ T, (∀ s, P s (e s)) ∧ ∀ (γ : Γ) s, e (γ • s) = γ • e s) :
    ∃! e : S ≃ T, (∀ s, Q s (e s)) ∧ ∀ (γ : Γ) s, e (γ • s) = γ • e s :=
  (existsUnique_congr (fun e : S ≃ T =>
    and_congr (forall_congr' (fun s => hpq s (e s))) Iff.rfl)).mp h

variable (k κ : Type) [Field k] [Field κ]
  [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  {C₁ C₂ X₁ X₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral X₁] [IsIntegral X₂]
  [CompactSpace X₁] [CompactSpace X₂] [QuasiSeparatedSpace X₁] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
  [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
  (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra κ Ω₁] [Algebra κ Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  [IsScalarTower k κ Ω₁] [IsScalarTower k κ Ω₂]
  [Algebra (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁)).functionField Ω₁]
  [Algebra (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂)).functionField Ω₂]
  [IsSepClosure (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁)).functionField Ω₁]
  [IsSepClosure (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂)).functionField Ω₂]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₁ j₁, Algebra s.val.toValuationSubring Ω₁]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₂ j₂, Algebra s.val.toValuationSubring Ω₂]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₁ j₁, IsScalarTower s.val.toValuationSubring
    (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁)).functionField Ω₁]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₂ j₂, IsScalarTower s.val.toValuationSubring
    (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂)).functionField Ω₂]
  (Q₁ : ∀ s : OriginalGeometricBoundaryPlace k κ c₁ j₁,
    Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω₁))
  (Q₂ : ∀ s : OriginalGeometricBoundaryPlace k κ c₂ j₂,
    Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω₂))
  [∀ s, (Q₁ s).IsMaximal] [∀ s, (Q₂ s).IsMaximal]

local notation "b" => Spec.algebraMap k κ
local notation "f₁" => j₁ ≫ c₁
local notation "f₂" => j₂ ≫ c₂
local notation "Xg₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)
local notation "Xg₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)
local notation "y₁" => Scheme.genericExtensionMorphism Xg₁ Ω₁
local notation "y₂" => Scheme.genericExtensionMorphism Xg₂ Ω₂
local notation "x₁" => y₁ ≫ Limits.pullback.snd b f₁
local notation "x₂" => y₂ ≫ Limits.pullback.snd b f₂
local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

variable (sigma sigma' : Set ℕ)

local notation "a₁" => TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π₁
local notation "a₂" => TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π₂
local notation "A₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom a₁)
local notation "A₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom a₂)
local notation "I₁" => intrinsicGeometricBoundaryInertia k κ c₁ j₁ Ω₁ Q₁ sigma sigma'
local notation "I₂" => intrinsicGeometricBoundaryInertia k κ c₂ j₂ Ω₂ Q₂ sigma sigma'

local notation "S₁" => GeometricBoundaryPoint k κ c₁ j₁
local notation "S₂" => GeometricBoundaryPoint k κ c₂ j₂
local notation "J₁" => originalGeometricBoundaryInertia k κ c₁ j₁ Ω₁ Q₁ sigma'
local notation "J₂" => originalGeometricBoundaryInertia k κ c₂ j₂ Ω₂ Q₂ sigma'

omit [Algebra κ Ω₁] [Algebra κ Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  [IsScalarTower k κ Ω₁] [IsScalarTower k κ Ω₂]
  [∀ s, (Q₁ s).IsMaximal] [∀ s, (Q₂ s).IsMaximal] in
private theorem tameMarked_boundaryInertia_map_iff
    (Φ : TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₁).toMonoidHom.ker ≃ₜ*
      TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₂).toMonoidHom.ker)
    (hΦ : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (Φ g) =
      TwoPrimeSet.arithmeticProjection sigma sigma' π₁ g)
    (s : S₁) (t : S₂) :
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma sigma' π₁ π₂ Φ hΦ
    let Φ₁ := TwoPrimeSet.abelianFirstGeometricEquivOfMarked sigma sigma' π₁ π₂ Φ hΦ
    (I₁ s : Subgroup A₁).map Φ₁.toMonoidHom = (I₂ t : Subgroup A₂) ↔
      (J₁ s : Subgroup _).map Φab.toMonoidHom = (J₂ t : Subgroup _) := by
  intro Φab Φ₁
  let e₁ := TwoPrimeSet.arithmeticAbelianGeometricEquiv sigma sigma' π₁
  let e₂ := TwoPrimeSet.arithmeticAbelianGeometricEquiv sigma sigma' π₂
  have hcomp : Φ₁.toMonoidHom.comp e₁.toMonoidHom = e₂.toMonoidHom.comp Φab.toMonoidHom :=
    MonoidHom.ext (TwoPrimeSet.abelianFirstGeometricEquivOfMarked_arithmeticAbelianGeometricEquiv
      sigma sigma' π₁ π₂ Φ hΦ)
  have hs := intrinsicGeometricBoundaryInertia_toSubgroup k κ c₁ j₁ Ω₁ Q₁ sigma sigma' s
  have ht := intrinsicGeometricBoundaryInertia_toSubgroup k κ c₂ j₂ Ω₂ Q₂ sigma sigma' t
  let g := Φ₁.toMonoidHom
  have hmap := congrArg (Subgroup.map g) hs
  have hiff := Iff.of_eq (congrArg₂ Eq hmap ht)
  exact hiff.trans (subgroup_map_eq_iff_of_commuting_maps
    e₁.toMonoidHom e₂.toMonoidHom e₂.injective Φab.toMonoidHom g hcomp
    (J₁ s : Subgroup _) (J₂ t : Subgroup _))

variable [IsCurveOver κ (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁)).functionField]
  [IsCurveOver κ (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂)).functionField]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₁ j₁, IsScalarTower κ s.val.toValuationSubring Ω₁]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₂ j₂, IsScalarTower κ s.val.toValuationSubring Ω₂]

-- The cofinal comparison is instantiated with both original tame inertia families.
/-- Matched finite charts recover the unique equivariant correspondence
of the original cusp inertia groups in the full abelian pro-`sigma'` quotient. -/
theorem tameMarked_existsUnique_boundaryEquiv_of_charts
    (hsub : sigma ⊆ sigma') (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr₁ : 3 ≤ Nat.card S₁) (hr₂ : 3 ≤ Nat.card S₂)
    (hκ₁ : y₁ ≫ Limits.pullback.fst b f₁ = ξ κ Ω₁)
    (hκ₂ : y₂ ≫ Limits.pullback.fst b f₂ = ξ κ Ω₂)
    (hb₁ : x₁ ≫ f₁ = ξ k Ω₁) (hb₂ : x₂ ≫ f₂ = ξ k Ω₂)
    (hc₁ : fieldFiberExtensionIso k κ Ω₁ ≪≫ (eqToIso (congrArg fiber hb₁)).symm =
      ((nonempty_fiber_iso (x₁ ≫ f₁) (ξ k κ)).some).symm)
    (hc₂ : fieldFiberExtensionIso k κ Ω₂ ≪≫ (eqToIso (congrArg fiber hb₂)).symm =
      ((nonempty_fiber_iso (x₂ ≫ f₂) (ξ k κ)).some).symm)
    (Φ : TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₁).toMonoidHom.ker ≃ₜ*
      TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₂).toMonoidHom.ker)
    (hΦ : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (Φ g) =
      TwoPrimeSet.arithmeticProjection sigma sigma' π₁ g)
    (hcharts : TwoPrimeSet.MatchedOpenBoundaryCharts sigma sigma' π₁ π₂ Φ hΦ
      (fun s => (I₁ s : Subgroup A₁)) (fun s => (I₂ s : Subgroup A₂))) :
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma sigma' π₁ π₂ Φ hΦ
    let : MulAction Gal(κ/k) S₁ := geometricBoundaryAction k κ c₁ j₁
    let : MulAction Gal(κ/k) S₂ := geometricBoundaryAction k κ c₂ j₂
    ∃! τ : S₁ ≃ S₂,
      (∀ s, (J₁ s : Subgroup _).map Φab.toMonoidHom = (J₂ (τ s) : Subgroup _)) ∧
      ∀ (γ : Gal(κ/k)) s, τ (γ • s) = γ • τ s := by
  intro Φab act₁ act₂
  obtain ⟨ℓ, hmem, hp, hℓ⟩ := hprime
  let : Fact ℓ.Prime := ⟨hp⟩
  let : Finite S₁ := finite_geometricBoundaryPoint k κ c₁ j₁
  let : Finite S₂ := finite_geometricBoundaryPoint k κ c₂ j₂
  have hs₁ : Function.Surjective π₁ := by
    intro σ
    obtain ⟨g, hg⟩ := arithmeticFundamentalGroupHom_surjective k κ f₁ x₁ σ
    exact ⟨tameProjection c₁ j₁ x₁ g,
      (tameArithmeticProjection_apply_projection k κ c₁ j₁ x₁ g).trans hg⟩
  have hs₂ : Function.Surjective π₂ := by
    intro σ
    obtain ⟨g, hg⟩ := arithmeticFundamentalGroupHom_surjective k κ f₂ x₂ σ
    exact ⟨tameProjection c₂ j₂ x₂ g,
      (tameArithmeticProjection_apply_projection k κ c₂ j₂ x₂ g).trans hg⟩
  let ρ₁ := TwoPrimeSet.abelianFirstGaloisConjugation sigma sigma' π₁ hs₁
  let ρ₂ := TwoPrimeSet.abelianFirstGaloisConjugation sigma sigma' π₂ hs₂
  let hρ := TwoPrimeSet.abelianFirstGeometricEquivOfMarked_galoisConjugation
    sigma sigma' π₁ hs₁ π₂ hs₂ Φ hΦ
  let : CompactSpace Xg₁ := QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd b f₁)
  let : CompactSpace Xg₂ := QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd b f₂)
  have hI₁ := intrinsicGeometricBoundaryInertia_injective
    k κ c₁ j₁ Ω₁ Q₁ sigma sigma' ℓ (hsub hmem) hℓ hr₁
  have hI₂ := intrinsicGeometricBoundaryInertia_injective
    k κ c₂ j₂ Ω₂ Q₂ sigma sigma' ℓ (hsub hmem) hℓ hr₂
  have hAI₁ := intrinsicGeometricBoundaryInertia_galois
    k κ c₁ j₁ Ω₁ Q₁ sigma sigma' hs₁ hκ₁ hb₁ hc₁
  have hAI₂ := intrinsicGeometricBoundaryInertia_galois
    k κ c₂ j₂ Ω₂ Q₂ sigma sigma' hs₂ hκ₂ hb₂ hc₂
  have hcorrespondence := TwoPrimeSet.existsUnique_equivariantBoundaryEquiv_of_matchedOpenSections
    sigma sigma' π₁ π₂ Φ hΦ ρ₁ ρ₂ hρ I₁ I₂ hI₁ hI₂ hAI₁ hAI₂ hcharts
  have hrel := tameMarked_boundaryInertia_map_iff k κ c₁ c₂ j₁ j₂ Q₁ Q₂ sigma sigma' Φ hΦ
  exact existsUnique_equivariantEquiv_congr (Γ := Gal(κ/k)) hrel hcorrespondence

end EtaleFundamentalGroups.Tame
