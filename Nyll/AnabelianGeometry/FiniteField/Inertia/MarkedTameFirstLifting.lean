/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.FiniteField.Inertia.LiftTameFirstInner
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedClosedPointReconstruction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.EtaleFundamentalGroups.Inertia.PointedFirstDecomposition
public import Nyll.ProCGroups.Abelian.FirstMapOfProjectedInner
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # A tame realization at the chosen scheme path recovers the full wild first action -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₁ ≫ c₁)]
  [GeometricallyConnected (j₂ ≫ c₂)]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))
local notation "ρ" => tameArithmeticProjection k κ c₂ j₂ η₂
local notation "q" => firstMapOverBase π₂ ρ (tameProjection c₂ j₂ η₂)
  (tameArithmeticProjection_apply_projection k κ c₂ j₂ η₂)

/-- A single comparison element on tame representatives gives one comparison
element on all étale representatives, at the same original scheme path.
No condition on the number of punctures or the residue degrees is needed. -/
theorem markedEtaleMixed_first_realization_of_tameFirst
    (hg : 0 < SmoothProperCurve.geometricGenus k c₂)
    (hhyper₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
    (hhyper₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
    (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hp : (p : ℕ) ∈ sigma)
    (hpq : (p : ℕ) ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (u : U₁ ≅ U₂) (v : X₁ ≅ X₂) (hu : u.hom ≫ j₂ = j₁ ≫ v.hom)
    (s : fiber (η₁ ≫ u.hom) ≅ fiber η₂)
    (δ : (arithmeticFirstProjection ρ).toMonoidHom.ker)
    (hδ : ∀ g : π₁ᵉᵗ(η₁), arithmeticFirstMk (ρ).toMonoidHom.ker
        (tameProjection c₂ j₂ η₂ (continuousConjAut s (fundamentalGroupHom u.hom η₁ g))) =
      δ.val⁻¹ * q (firstEquivOfMarked sigma π₁ π₂ e he
        (arithmeticFirstMk (π₁).toMonoidHom.ker g)) * δ.val) :
    let E := firstEquivOfMarked sigma π₁ π₂ e he
    let T := fun g => continuousConjAut s (fundamentalGroupHom u.hom η₁ g)
    (∀ g : (π₁).toMonoidHom.ker, arithmeticFirstMk (π₂).toMonoidHom.ker (T g.val) =
      E (arithmeticFirstMk (π₁).toMonoidHom.ker g.val)) ∧
    ∃ b : (arithmeticFirstProjection π₂).toMonoidHom.ker,
      ∀ g : π₁ᵉᵗ(η₁), arithmeticFirstMk (π₂).toMonoidHom.ker (T g) =
        b.val⁻¹ * E (arithmeticFirstMk (π₁).toMonoidHom.ker g) * b.val := by
  intro E T
  have : GeometricallyConnected c₁ :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c₁
  have : (pullback u.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  let J := (fundamentalGroupEquivOfPullbackEquivalence u.hom η₁).trans (continuousConjAut s)
  have hE := firstEquivOfMarked_over_base sigma π₁ π₂ e he
  obtain ⟨f, hmk, hf, ht⟩ := exists_firstMap_of_projected_inner π₁ π₂ ρ
    (tameProjection c₂ j₂ η₂) (tameArithmeticProjection_apply_projection k κ c₂ j₂ η₂)
    E hE J δ hδ
  have hD (x : FirstCoverClosedPoint j₁ Ω₁ π₁) :
      ∃ y : FirstCoverClosedPoint j₂ Ω₂ π₂,
        (MulAction.stabilizer P₁ x.val).map (E).toMonoidHom = MulAction.stabilizer P₂ y.val :=
    ⟨firstCoverClosedPointMapOfMarkedSigma
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hp (ringChar k) hpq e he hhyper₁ hhyper₂ x,
      firstCoverClosedPointMapOfMarkedSigma_decomposition
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hp (ringChar k) hpq e he hhyper₁ hhyper₂ x⟩
  have hfD (x : FirstCoverClosedPoint j₁ Ω₁ π₁) :
      ∃ y : FirstCoverClosedPoint j₂ Ω₂ π₂,
        (MulAction.stabilizer P₁ x.val).map f.toMonoidHom = MulAction.stabilizer P₂ y.val := by
    obtain ⟨y, hcenter, hy⟩ := exists_pointedScheme_firstDecomposition
      u j₁ j₂ v hu π₁ π₂ s f.toMulEquiv hmk x.val
    refine ⟨⟨y, ?_⟩, hy⟩
    rw [hcenter, ← Set.image_singleton]
    exact v.hom.homeomorph.isClosedMap _ x.property
  obtain ⟨hgeom, b, hb⟩ := markedFirst_geometric_eq_and_inner_of_tameFirst_inner
    k κ c₁ c₂ j₁ j₂ hg E f hE hf hD hfD δ ht
  refine ⟨?_, b, fun g => (hmk g).symm.trans (hb _)⟩
  intro g
  let a : (arithmeticFirstProjection π₁).toMonoidHom.ker :=
    ⟨arithmeticFirstMk (π₁).toMonoidHom.ker g.val, g.property⟩
  exact (hmk g.val).symm.trans (hgeom a).symm

end AnabelianGeometry.FiniteField
