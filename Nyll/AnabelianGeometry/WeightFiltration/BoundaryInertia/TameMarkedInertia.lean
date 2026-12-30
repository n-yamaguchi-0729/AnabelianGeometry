module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMarkedBoundaryCharts
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedTameType
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMarkedInertiaFromCharts

/-! # Reconstruction of the original cuspidal inertia groups -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open EtaleFundamentalGroups.Inertia SchemeTheory ProCGroups ProCGroups.ProC
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Field κ] [PerfectField k] [Field.FG k]
  [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  {C₁ C₂ X₁ X₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral X₁] [IsIntegral X₂]
  [IsNormalIntegral X₁] [IsNormalIntegral X₂] [IsLocallyNoetherian X₁] [IsLocallyNoetherian X₂]
  [CompactSpace X₁] [CompactSpace X₂] [QuasiSeparatedSpace X₁] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
  [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
  (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  [QuasiCompact (j₁ ≫ c₁)] [QuasiCompact (j₂ ≫ c₂)]
  [QuasiSeparated (j₁ ≫ c₁)] [QuasiSeparated (j₂ ≫ c₂)]
  [IsNormalIntegral (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)]
  [IsNormalIntegral (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)]
  [IsLocallyNoetherian (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)]
  [IsLocallyNoetherian (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)]
  {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra X₁.functionField Ω₁] [Algebra X₂.functionField Ω₂]
  [IsSepClosure X₁.functionField Ω₁] [IsSepClosure X₂.functionField Ω₂]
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

variable [IsCurveOver κ (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁)).functionField]
  [IsCurveOver κ (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂)).functionField]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₁ j₁, IsScalarTower κ s.val.toValuationSubring Ω₁]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₂ j₂, IsScalarTower κ s.val.toValuationSubring Ω₂]

local notation "S₁" => GeometricBoundaryPoint k κ c₁ j₁
local notation "S₂" => GeometricBoundaryPoint k κ c₂ j₂
local notation "J₁" => originalGeometricBoundaryInertia k κ c₁ j₁ Ω₁ Q₁ sigma'
local notation "J₂" => originalGeometricBoundaryInertia k κ c₂ j₂ Ω₂ Q₂ sigma'

-- The cofinal comparison is instantiated with both original tame inertia families.
/-- The original marked mixed arithmetic isomorphism induces a unique equivariant bijection of
the geometric cusp points carrying their actual inertia groups in the full abelian
pro-`sigma'` quotient. -/
theorem tameMarked_existsUnique_boundaryEquiv_preserving_inertia
    (hsub : sigma ⊆ sigma') (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr₁ : 3 ≤ Nat.card S₁)
    (hx₁ : x₁ = X₁.genericExtensionMorphism Ω₁) (hx₂ : x₂ = X₂.genericExtensionMorphism Ω₂)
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
      TwoPrimeSet.arithmeticProjection sigma sigma' π₁ g) :
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma sigma' π₁ π₂ Φ hΦ
    let : MulAction Gal(κ/k) S₁ := geometricBoundaryAction k κ c₁ j₁
    let : MulAction Gal(κ/k) S₂ := geometricBoundaryAction k κ c₂ j₂
    ∃! τ : S₁ ≃ S₂,
      (∀ s, (J₁ s : Subgroup _).map Φab.toMonoidHom = (J₂ (τ s) : Subgroup _)) ∧
      ∀ (γ : Gal(κ/k)) s, τ (γ • s) = γ • τ s := by
  intro Φab act₁ act₂
  obtain ⟨ℓ, hmem, hp, hℓ⟩ := hprime
  let : Fact ℓ.Prime := ⟨hp⟩
  have hr : Nat.card S₁ = Nat.card S₂ := by
    have hh : 2 < 2 * geometricGenus k c₁ + Nat.card S₁ :=
      lt_of_lt_of_le hr₁ (Nat.le_add_left _ _)
    have hType := (tameMarked_hyperbolic_iff_and_type k κ c₁ c₂ j₁ j₂ x₁ x₂
      sigma sigma' hsub ⟨ℓ, hmem, hp, hℓ⟩ Φ hΦ).2 hh
    exact congrArg Prod.snd hType
  have hr₂ : 3 ≤ Nat.card S₂ := hr ▸ hr₁
  have hn₁ : Nonempty (OriginalGeometricBoundaryPlace k κ c₁ j₁) :=
    (originalGeometricBoundaryEquiv k κ c₁ j₁).nonempty_congr.mp
      (Nat.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) hr₁)).1
  have hn₂ : Nonempty (OriginalGeometricBoundaryPlace k κ c₂ j₂) :=
    (originalGeometricBoundaryEquiv k κ c₂ j₂).nonempty_congr.mp
      (Nat.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) hr₂)).1
  have hcharts := tameMarked_openBoundaryCharts k κ c₁ c₂ j₁ j₂ Q₁ Q₂ sigma sigma'
    ℓ hℓ hsub hmem hn₁ hn₂ hx₁ hx₂ hκ₁ hκ₂ hb₁ hb₂ hc₁ hc₂ Φ hΦ
  exact tameMarked_existsUnique_boundaryEquiv_of_charts k κ c₁ c₂ j₁ j₂ Q₁ Q₂
    sigma sigma' hsub ⟨ℓ, hmem, hp, hℓ⟩ hr₁ hr₂ hκ₁ hκ₂ hb₁ hb₂ hc₁ hc₂ Φ hΦ hcharts

end EtaleFundamentalGroups.Tame
