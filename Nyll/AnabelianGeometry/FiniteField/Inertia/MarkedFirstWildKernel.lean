/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedBasePointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedClosedPointReconstruction
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.FirstCoverStalkInertia
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.FirstCoverWildTest
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient

/-! # Transport of the entire first wild kernel by a marked mixed equivalence -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

universe u v

variable (k κ : Type u) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (hpq : (p : ℕ) ≠ ringChar k)

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))) x)
  (hhyperbolic₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- A target first-quotient map killing all original wild inertia still kills
all original wild inertia after pullback along the marked mixed equivalence.
In particular the first layer retains its tame characteristic-primary part. -/
theorem firstEquivOfMarked_tameProjection_ker_le
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (q : P₂ →ₜ* H)
    (hq : (tameProjection c₂ j₂ η₂).toMonoidHom.ker ≤
      (firstQuotientPullback π₂ q).toMonoidHom.ker) :
    (tameProjection c₁ j₁ η₁).toMonoidHom.ker ≤
      (firstQuotientPullback π₁
        (q.comp (ContinuousMonoidHom.ofClass e₁))).toMonoidHom.ker := by
  have ht₁ := arithmeticFirstCover_hasStalkInertia j₁ k κ c₁
  have ht₂ := arithmeticFirstCover_hasStalkInertia j₂ k κ c₂
  apply (tameProjection_ker_le_first_iff k c₁ j₁ π₁ ht₁ _).mpr
  intro x hx hb
  let z : FirstCoverClosedPoint j₁ Ω₁ π₁ := ⟨x, hx⟩
  let y := firstCoverClosedPointEquivOfMarkedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma (ringChar k) hpq e he hhyperbolic₁ hhyperbolic₂ z
  have hy : firstCoverNormalizationBase j₂ Ω₂ π₂ y.val ∉ Set.range j₂ :=
    fun h => hb ((firstCoverClosedPointMapOfMarkedSigma_interior_iff
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma (ringChar k) hpq e he
        hhyperbolic₁ hhyperbolic₂ z).mp h)
  have hI :
      (MulAction.stabilizer P₁ x ⊓ (arithmeticFirstProjection π₁).toMonoidHom.ker).map
          (e₁).toMonoidHom =
        MulAction.stabilizer P₂ y.val ⊓ (arithmeticFirstProjection π₂).toMonoidHom.ker :=
    firstCoverClosedPointMapOfMarkedSigma_inertia
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma (ringChar k) hpq e he hhyperbolic₁ hhyperbolic₂ z
  have h := (tameProjection_ker_le_first_iff k c₂ j₂ π₂ ht₂ q).mp hq y.val y.property hy
  rw [← hI, Subgroup.map_map] at h
  exact h

end AnabelianGeometry.FiniteField
