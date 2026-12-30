/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers

/-! # The first quotient of the actual arithmetic three-step group -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups

universe u v

/-- Passing from three steps to the mixed quotient preserves the images of
representatives on the original first arithmetic quotient. -/
theorem firstEquivOfMarked_mixedOfThreeStep_apply_mk
    {P Q : Type u} {Γ : Type v} [Group P] [Group Q] [Group Γ]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Γ]
    [IsTopologicalGroup P] [IsTopologicalGroup Q]
    [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q] [T2Space Γ]
    (sigma : Set ℕ) (p : P →ₜ* Γ) (q : Q →ₜ* Γ)
    [CompactSpace p.toMonoidHom.ker] [CompactSpace q.toMonoidHom.ker]
    (Φ : ArithmeticThreeStepQuotient p.toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient q.toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticThreeStepProjection q (Φ a) = arithmeticThreeStepProjection p a)
    (g : P) (h : Q)
    (hmatch : Φ (arithmeticThreeStepMk p.toMonoidHom.ker g) =
      arithmeticThreeStepMk q.toMonoidHom.ker h) :
    let ψ := mixedEquivOfThreeStep sigma p q Φ hΦ
    let hψ := mixedEquivOfThreeStep_over_base sigma p q Φ hΦ
    firstEquivOfMarked sigma p q ψ hψ (arithmeticFirstMk p.toMonoidHom.ker g) =
      arithmeticFirstMk q.toMonoidHom.ker h := by
  intro ψ hψ
  let m := arithmeticThreeStepMixedEquiv sigma p
  let n := arithmeticThreeStepMixedEquiv sigma q
  let c := arithmeticCongr sigma (arithmeticThreeStepProjection p).toMonoidHom.ker
    (arithmeticThreeStepProjection q).toMonoidHom.ker Φ
    (threeStepKernel_map_equiv p q Φ hΦ)
  let g' := arithmeticMk sigma p.toMonoidHom.ker g
  let h' := arithmeticMk sigma q.toMonoidHom.ker h
  have hMixed : ψ g' = h' := by
    apply n.injective
    change n (n.symm (c (m g'))) = n h'
    rw [n.apply_symm_apply]
    change c (arithmeticMk sigma _ (arithmeticThreeStepMk p.toMonoidHom.ker g)) =
      arithmeticMk sigma _ (arithmeticThreeStepMk q.toMonoidHom.ker h)
    rw [arithmeticCongr_apply_mk, hmatch]
  change firstEquivOfMarked sigma p q ψ hψ (firstProjection p.toMonoidHom.ker sigma g') =
    firstProjection q.toMonoidHom.ker sigma h'
  rw [firstEquivOfMarked_firstProjection, hMixed]

/-- An isomorphism over the original arithmetic Galois group on the
three-step quotients gives a marked mixed isomorphism. Its first quotient
sends the same original geometric and arithmetic representatives. -/
theorem exists_arithmeticMixedEquiv_of_threeStep_with_first_comparison
    (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]
    {X₁ X₂ : Scheme.{u}} (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    {E₁ E₂ : Type u} [Field E₁] [Field E₂] [IsSepClosed E₁] [IsSepClosed E₂]
    (x₁ : Spec (.of E₁) ⟶ X₁) (x₂ : Spec (.of E₂) ⟶ X₂)
    (sigma : Set ℕ) :
    let π₁ := arithmeticFundamentalGroupHom k Ω f₁ x₁
    let π₂ := arithmeticFundamentalGroupHom k Ω f₂ x₂
    ∀ (Φ : ArithmeticThreeStepQuotient π₁.toMonoidHom.ker ≃ₜ*
          ArithmeticThreeStepQuotient π₂.toMonoidHom.ker)
      (_ : ∀ a, arithmeticThreeStepProjection π₂ (Φ a) = arithmeticThreeStepProjection π₁ a),
      ∃ (ψ : ArithmeticQuotient sigma π₁.toMonoidHom.ker ≃ₜ*
              ArithmeticQuotient sigma π₂.toMonoidHom.ker)
        (hψ : ∀ a, arithmeticProjection sigma π₂ (ψ a) = arithmeticProjection sigma π₁ a),
        ∀ g : π₁ᵉᵗ(x₁), ∀ h : π₁ᵉᵗ(x₂),
          Φ (arithmeticThreeStepMk π₁.toMonoidHom.ker g) =
              arithmeticThreeStepMk π₂.toMonoidHom.ker h →
          firstEquivOfMarked sigma π₁ π₂ ψ hψ (arithmeticFirstMk π₁.toMonoidHom.ker g) =
            arithmeticFirstMk π₂.toMonoidHom.ker h := by
  intro π₁ π₂ Φ hΦ
  let ψ := mixedEquivOfThreeStep sigma π₁ π₂ Φ hΦ
  let hψ := mixedEquivOfThreeStep_over_base sigma π₁ π₂ Φ hΦ
  refine ⟨ψ, hψ, ?_⟩
  intro g h hmatch
  exact firstEquivOfMarked_mixedOfThreeStep_apply_mk sigma π₁ π₂ Φ hΦ g h hmatch

end EtaleFundamentalGroups
