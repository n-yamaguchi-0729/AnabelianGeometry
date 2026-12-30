/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedTameMixedDescent
public import Nyll.AnabelianGeometry.FiniteField.OriginalOpenBoundaryGeometry
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRationalPointNeighborhoods
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedHyperbolicType
public import Nyll.EtaleFundamentalGroups.Tame.EmptyBoundaryTameComparison
public import Nyll.ProCGroups.Abelian.ArithmeticMixedEquivDescent

/-! # Étale to tame mixed descent for every hyperbolic source -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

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
local notation "ρ₁" => tameArithmeticProjection k κ c₁ j₁ η₁
local notation "ρ₂" => tameArithmeticProjection k κ c₂ j₂ η₂
local notation "s₁" => tameProjection c₁ j₁ η₁
local notation "s₂" => tameProjection c₂ j₂ η₂
local notation "b₁" => tameArithmeticProjection_apply_projection k κ c₁ j₁ η₁
local notation "b₂" => tameArithmeticProjection_apply_projection k κ c₂ j₂ η₂

local notation "g₁" => SmoothProperCurve.geometricGenus k c₁
local notation "g₂" => SmoothProperCurve.geometricGenus k c₂
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c₁ j₁)
local notation "r₂" => Nat.card (GeometricBoundaryPoint k κ c₂ j₂)

/-- A marked generic étale isomorphism descends to the original tame groups
whenever only the derived prime set omits the characteristic. Both proper and
punctured sources, including type (1,1), are covered by the same square. -/
theorem exists_genericTameMixedEquiv_of_hyperbolic
    (sigma : Set ℕ) (hp : ringChar k ∉ sigma) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime)
    (hHyper : 2 < 2 * g₁ + r₁)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ x, arithmeticProjection sigma π₂ (e x) = arithmeticProjection sigma π₁ x) :
    ∃ E : ArithmeticQuotient sigma (ρ₁).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (ρ₂).toMonoidHom.ker,
      (∀ z, E (arithmeticMap sigma π₁ ρ₁ s₁ (ContinuousMonoidHom.id Gal(κ/k)) b₁ z) =
        arithmeticMap sigma π₂ ρ₂ s₂ (ContinuousMonoidHom.id Gal(κ/k)) b₂ (e z)) ∧
      ∀ z, arithmeticProjection sigma ρ₂ (E z) = arithmeticProjection sigma ρ₁ z := by
  obtain ⟨ℓ, hℓ, hprime⟩ := hPrime
  have hne : ℓ ≠ ringChar k := fun h => hp (h ▸ hℓ)
  have ht := finiteField_markedMixed_hyperbolic_iff_and_type
    k κ c₁ c₂ j₁ j₂ η₁ η₂ sigma ⟨ℓ, hℓ, hprime, hne⟩ e he
  have hr : r₁ = r₂ := congrArg Prod.snd (ht.2 hHyper)
  rcases originalOpenGeometry_of_boundaryCard_eq k κ c₁ j₁ c₂ j₂ hr with h | h
  · have : IsAffine U₁ := isAffine_of_nonempty_curve_boundary k κ c₁ j₁ h.1
    have : IsAffine U₂ := isAffine_of_nonempty_curve_boundary k κ c₂ j₂ h.2
    let p : ℕ+ := ⟨ℓ, hprime.pos⟩
    have : Fact (p : ℕ).Prime := ⟨hprime⟩
    have h₂ : 2 < 2 * g₂ + r₂ := ht.1.mp hHyper
    exact exists_markedTameMixedEquiv_of_markedEtaleMixed
      k κ c₁ c₂ j₁ j₂ sigma p hℓ hne hp e he (by omega) (by omega)
  · have : IsIso j₁ := h.1
    have : IsIso j₂ := h.2
    apply exists_arithmeticMap_equiv_of_ker_le sigma π₁ π₂ ρ₁ ρ₂ s₁ s₂
      (tameProjection_surjective c₁ j₁ η₁) (tameProjection_surjective c₂ j₂ η₂)
      b₁ b₂ e he
    · intro x hx
      have h1 : x = 1 :=
        (tameProjection_bijective_of_surjective_open c₁ j₁ j₁.homeomorph.surjective η₁).1
          (hx.trans (map_one s₁).symm)
      rw [h1, map_one, map_one, map_one]
    · intro x hx
      have h1 : x = 1 :=
        (tameProjection_bijective_of_surjective_open c₂ j₂ j₂.homeomorph.surjective η₂).1
          (hx.trans (map_one s₂).symm)
      rw [h1, map_one, map_one, map_one]

end AnabelianGeometry.FiniteField
