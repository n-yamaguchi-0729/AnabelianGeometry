module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMarkedBoundaryChartsAt
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.MatchedFiniteStageCovers

/-! # Matched finite charts of the original marked arithmetic quotients -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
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

local notation "a₁" => TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π₁
local notation "a₂" => TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π₂
local notation "A₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom a₁)
local notation "A₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom a₂)
local notation "I₁" => intrinsicGeometricBoundaryInertia k κ c₁ j₁ Ω₁ Q₁ sigma sigma'
local notation "I₂" => intrinsicGeometricBoundaryInertia k κ c₂ j₂ Ω₂ Q₂ sigma sigma'

-- Each geometric field chart retains its dependent deck and primary group coordinates.
/-- The actual covers over matched open arithmetic sections compare the
original cusp inertia images and the actual intermediate boundary counts. -/
theorem tameMarked_openBoundaryCharts
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) (hs : sigma ⊆ sigma') (hm : ℓ ∈ sigma)
    (h₁ : Nonempty (OriginalGeometricBoundaryPlace k κ c₁ j₁))
    (h₂ : Nonempty (OriginalGeometricBoundaryPlace k κ c₂ j₂))
    (hx₁ : x₁ = X₁.genericExtensionMorphism Ω₁) (hx₂ : x₂ = X₂.genericExtensionMorphism Ω₂)
    (hκ₁ : y₁ ≫ Limits.pullback.fst b f₁ = ξ κ Ω₁)
    (hκ₂ : y₂ ≫ Limits.pullback.fst b f₂ = ξ κ Ω₂)
    (hb₁ : x₁ ≫ f₁ = ξ k Ω₁) (hb₂ : x₂ ≫ f₂ = ξ k Ω₂)
    (hc₁ : fieldFiberExtensionIso k κ Ω₁ ≪≫ (eqToIso (congrArg fiber hb₁)).symm =
      ((nonempty_fiber_iso (x₁ ≫ f₁) (ξ k κ)).some).symm)
    (hc₂ : fieldFiberExtensionIso k κ Ω₂ ≪≫ (eqToIso (congrArg fiber hb₂)).symm =
      ((nonempty_fiber_iso (x₂ ≫ f₂) (ξ k κ)).some).symm)
    (e : TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₁).toMonoidHom.ker ≃ₜ*
      TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₂).toMonoidHom.ker)
    (he : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (e g) =
      TwoPrimeSet.arithmeticProjection sigma sigma' π₁ g) :
    TwoPrimeSet.MatchedOpenBoundaryCharts sigma sigma' π₁ π₂ e he
      (fun s => (I₁ s : Subgroup A₁)) (fun s => (I₂ s : Subgroup A₂)) := by
  apply (TwoPrimeSet.matchedOpenBoundaryCharts_iff_forall sigma sigma' π₁ π₂ e he
    (fun s => (I₁ s : Subgroup A₁)) (fun s => (I₂ s : Subgroup A₂))).mpr
  intro U
  let covers := matchedFiniteStageCovers k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma sigma' e he U
  let G := covers.constants
  let E := arithmeticCoverFixedField G
  let : Module.Finite k E := arithmeticCoverFixedField_finiteDimensional G
  let : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  let : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let : IsAlgClosure E κ := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  let : PerfectField E := Algebra.IsAlgebraic.perfectField k
  exact tameMarked_openBoundaryCharts_at k κ c₁ c₂ j₁ j₂ Q₁ Q₂ sigma sigma' ℓ hℓ hs hm
    h₁ h₂ hx₁ hx₂ hκ₁ hκ₂ hb₁ hb₂ hc₁ hc₂ e he U E covers.first covers.second

end EtaleFundamentalGroups.Tame
