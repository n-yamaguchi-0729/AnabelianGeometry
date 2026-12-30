/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedTameFirstLifting
public import Nyll.AnabelianGeometry.FiniteField.OriginalOpenBoundaryGeometry
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRationalPointNeighborhoods
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedHyperbolicType
public import Nyll.EtaleFundamentalGroups.Tame.EmptyBoundaryTameComparison
public import Nyll.ProCGroups.Abelian.FirstInnerProjectionEquiv
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Lifting a tame comparison for a positive-genus hyperbolic source -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂
local notation "ρ₂" => tameArithmeticProjection k κ c₂ j₂ η₂
local notation "s₂" => tameProjection c₂ j₂ η₂
local notation "b₂" => tameArithmeticProjection_apply_projection k κ c₂ j₂ η₂

local notation "g₁" => SmoothProperCurve.geometricGenus k c₁
local notation "g₂" => SmoothProperCurve.geometricGenus k c₂
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c₁ j₁)
local notation "r₂" => Nat.card (GeometricBoundaryPoint k κ c₂ j₂)

/-- A tame first realization lifts at the same path to the original full first
realization for every positive-genus hyperbolic source, proper or punctured. -/
theorem etalePositiveGenus_first_realization_of_tameFirst
    (hg : 0 < g₁)
    (hHyper : 2 < 2 * g₁ + r₁)
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (u : U₁ ≅ U₂) (v : C₁ ≅ C₂) (hu : u.hom ≫ j₂ = j₁ ≫ v.hom)
    (s : fiber (η₁ ≫ u.hom) ≅ fiber η₂)
    (δ : (arithmeticFirstProjection ρ₂).toMonoidHom.ker)
    (hδ : ∀ g : π₁ᵉᵗ(η₁), arithmeticFirstMk (ρ₂).toMonoidHom.ker
        (s₂ (continuousConjAut s (fundamentalGroupHom u.hom η₁ g))) =
      δ.val⁻¹ * firstMapOverBase π₂ ρ₂ s₂ b₂ (firstEquivOfMarked sigma π₁ π₂ e he
        (arithmeticFirstMk (π₁).toMonoidHom.ker g)) * δ.val) :
    let E := firstEquivOfMarked sigma π₁ π₂ e he
    let T := fun g => continuousConjAut s (fundamentalGroupHom u.hom η₁ g)
    (∀ g : (π₁).toMonoidHom.ker, arithmeticFirstMk (π₂).toMonoidHom.ker (T g.val) =
      E (arithmeticFirstMk (π₁).toMonoidHom.ker g.val)) ∧
    ∃ b : (arithmeticFirstProjection π₂).toMonoidHom.ker,
      ∀ g : π₁ᵉᵗ(η₁), arithmeticFirstMk (π₂).toMonoidHom.ker (T g) =
        b.val⁻¹ * E (arithmeticFirstMk (π₁).toMonoidHom.ker g) * b.val := by
  intro E T
  have ht := finiteField_markedMixed_hyperbolic_iff_and_type
    k κ c₁ c₂ j₁ j₂ η₁ η₂ sigma hPrime e he
  have hr : r₁ = r₂ := congrArg Prod.snd (ht.2 hHyper)
  rcases originalOpenGeometry_of_boundaryCard_eq k κ c₁ j₁ c₂ j₂ hr with h | h
  · have : IsAffine U₁ := isAffine_of_nonempty_curve_boundary k κ c₁ j₁ h.1
    have : IsAffine U₂ := isAffine_of_nonempty_curve_boundary k κ c₂ j₂ h.2
    have hg₂ : 0 < g₂ := (show g₁ = g₂ from congrArg Prod.fst (ht.2 hHyper)) ▸ hg
    have h₂ : 2 < 2 * g₂ + r₂ := ht.1.mp hHyper
    obtain ⟨ℓ, hℓ, hl, hne⟩ := hPrime
    let p : ℕ+ := ⟨ℓ, hl.pos⟩
    have : Fact (p : ℕ).Prime := ⟨hl⟩
    exact markedEtaleMixed_first_realization_of_tameFirst k κ c₁ c₂ j₁ j₂
      hg₂ (by omega) (by omega) sigma p hℓ hne e he u v hu s δ hδ
  · have : IsIso j₂ := h.2
    have : T1Space Gal(κ/k) := @T2Space.t1Space _ (krullTopology k κ)
      (krullTopology_t2 (K := k) (L := κ))
    have : CompactSpace (π₂).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker π₂
    exact first_geometric_eq_and_inner_of_projection_equiv π₁ π₂ ρ₂ s₂ b₂
      (tameProjectionEquivOfSurjectiveOpen c₂ j₂ j₂.homeomorph.surjective η₂)
      (tameProjectionEquivOfSurjectiveOpen_apply c₂ j₂ j₂.homeomorph.surjective η₂)
      E (firstEquivOfMarked_over_base sigma π₁ π₂ e he) T δ hδ

end AnabelianGeometry.FiniteField
