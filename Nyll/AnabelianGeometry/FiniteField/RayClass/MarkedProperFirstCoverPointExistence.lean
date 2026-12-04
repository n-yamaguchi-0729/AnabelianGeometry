/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedFirstCoverPointExistence

/-! # Rational points on marked finite étale covers of proper curves -/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve EtaleFundamentalGroups
open EtaleFundamentalGroups.Tame ProCGroups ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.FiniteField EtaleCohomology.Classical NeronModelInfra

namespace AnabelianGeometry.FiniteField

section FirstCoverPoints

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ U₁ C₂ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsLocallyNoetherian U₁] [CompactSpace U₁] [QuasiSeparatedSpace U₁]
  [IsIntegral C₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂] [CompactSpace U₂] [QuasiSeparatedSpace U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  (j₁ : U₁ ⟶ C₁) [IsOpenImmersion j₁] [IsIso j₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₂] [IsIso j₂]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂]
  [Algebra k Ω₁] [Algebra κ Ω₁] [IsScalarTower k κ Ω₁]
  [Algebra k Ω₂] [Algebra κ Ω₂] [IsScalarTower k κ Ω₂]
  (xi₁ : Spec (.of Ω₁) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
  (xi₂ : Spec (.of Ω₂) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))

local notation "b" => Spec.algebraMap k κ
local notation "x₁" => xi₁ ≫ Limits.pullback.snd b (j₁ ≫ c₁)
local notation "x₂" => xi₂ ≫ Limits.pullback.snd b (j₂ ≫ c₂)
local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂
local notation "D₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)
local notation "D₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂)

omit [IsSepClosed κ] in
/-- The marked H¹ comparison preserves rational point existence on the
corresponding actual finite étale covers of proper curves. -/
theorem nonempty_markedProperTameFirstCover_points_iff
    (hX₁ : x₁ = U₁.genericExtensionMorphism Ω₁)
    (hX₂ : x₂ = U₂.genericExtensionMorphism Ω₂)
    (hκ₁ : xi₁ ≫ Limits.pullback.fst b (j₁ ≫ c₁) = Spec.algebraMap κ Ω₁)
    (hκ₂ : xi₂ ≫ Limits.pullback.fst b (j₂ ≫ c₂) = Spec.algebraMap κ Ω₂)
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma D₁ ≃ₜ* ArithmeticQuotient sigma D₂)
    (hΦ : ∀ g, arithmeticProjection sigma π₂ (Φ g) = arithmeticProjection sigma π₁ g)
    (H : OpenSubgroup (ArithmeticFirstQuotient D₁))
    (hH : Function.Surjective
      ((arithmeticFirstProjection π₁).toMonoidHom.comp H.toSubgroup.subtype))
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let H₂ := transportFirstOpenSubgroup sigma π₁ π₂ Φ hΦ H
    let N₁ := (firstCoverArithmeticSubgroup D₁ H).comap
      (tameProjection c₁ j₁ x₁).toMonoidHom (tameProjection c₁ j₁ x₁).continuous_toFun
    let N₂ := (firstCoverArithmeticSubgroup D₂ H₂).comap
      (tameProjection c₂ j₂ x₂).toMonoidHom (tameProjection c₂ j₂ x₂).continuous_toFun
    let A₁ := openSubgroupCover (fiber x₁) N₁
    let A₂ := openSubgroupCover (fiber x₂) N₂
    let : A₁.left.Over (Spec (.of k)) := ⟨A₁.hom ≫ (j₁ ≫ c₁)⟩
    let : A₂.left.Over (Spec (.of k)) := ⟨A₂.hom ≫ (j₂ ≫ c₂)⟩
    Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) (A₁.left ↘ Spec (.of k))) ↔
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) (A₂.left ↘ Spec (.of k))) := by
  intro H₂ N₁ N₂ A₁ A₂ over₁ over₂
  let Ψ := firstEquivOfMarked sigma π₁ π₂ Φ hΦ
  have hH₂ : Function.Surjective
      ((arithmeticFirstProjection π₂).toMonoidHom.comp H₂.toSubgroup.subtype) := by
    intro γ
    obtain ⟨q, hq⟩ := hH γ
    have hmem : Ψ q.val ∈ H₂ := by
      change Ψ.symm (Ψ q.val) ∈ H
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact q.property
    exact ⟨⟨Ψ q.val, hmem⟩,
      (firstEquivOfMarked_over_base sigma π₁ π₂ Φ hΦ q.val).trans hq⟩
  have : IsFiniteEtale A₁.hom := A₁.prop
  have : IsFiniteEtale A₂.hom := A₂.prop
  have : IsProper (j₁ ≫ c₁) := inferInstance
  have : IsProper (A₁.left ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (A₁.hom ≫ (j₁ ≫ c₁)))
  have : IsProper (j₂ ≫ c₂) := inferInstance
  have : IsProper (A₂.left ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (A₂.hom ≫ (j₂ ≫ c₂)))
  have : SmoothOfRelativeDimension 1 (j₁ ≫ c₁) :=
    smoothOfRelativeDimension_comp 0 1 j₁ c₁
  have : SmoothOfRelativeDimension 1 (j₂ ≫ c₂) :=
    smoothOfRelativeDimension_comp 0 1 j₂ c₂
  have : SmoothOfRelativeDimension 1 (A₁.left ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_comp 0 1 A₁.hom (j₁ ≫ c₁)
  have : SmoothOfRelativeDimension 1 (A₂.left ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_comp 0 1 A₂.hom (j₂ ≫ c₂)
  have : Smooth (A₁.left ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth 1 (A₁.left ↘ Spec (.of k))
  have : Smooth (A₂.left ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth 1 (A₂.left ↘ Spec (.of k))
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have : ConnectedSpace ↑(Limits.pullback b (A₁.left ↘ Spec (.of k))) :=
    connectedSpace_tameFirstCover k κ c₁ j₁ xi₁ H hH
  have : ConnectedSpace ↑(Limits.pullback b (A₂.left ↘ Spec (.of k))) :=
    connectedSpace_tameFirstCover k κ c₂ j₂ xi₂ H₂ hH₂
  have : IsIntegral (Limits.pullback b (A₁.left ↘ Spec (.of k)) : Scheme.{u}) :=
    isIntegral_of_smooth_of_preconnectedSpace (Limits.pullback.fst b (A₁.left ↘ Spec (.of k)))
  have : IsIntegral (Limits.pullback b (A₂.left ↘ Spec (.of k)) : Scheme.{u}) :=
    isIntegral_of_smooth_of_preconnectedSpace (Limits.pullback.fst b (A₂.left ↘ Spec (.of k)))
  have : GeometricallyIntegral (A₁.left ↘ Spec (.of k)) :=
    geometricallyIntegral_of_integral_recovered_cover (κ := κ) _ (Iso.refl _)
  have : GeometricallyIntegral (A₂.left ↘ Spec (.of k)) :=
    geometricallyIntegral_of_integral_recovered_cover (κ := κ) _ (Iso.refl _)
  have : GeometricallyConnected (A₁.left ↘ Spec (.of k)) :=
    GeometricallyIrreducible.geometricallyConnected _
  have : GeometricallyConnected (A₂.left ↘ Spec (.of k)) :=
    GeometricallyIrreducible.geometricallyConnected _
  have hunit : IsUnit (ℓ : k) := isUnit_iff_ne_zero.mpr
    (CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : ℓ.Prime) hℓp.symm)
  let : Fintype k := Fintype.ofFinite k
  have coverComparison := exists_original_tameFirstCover_h1_frobenius_comparison
    k κ c₁ j₁ c₂ j₂ xi₁ xi₂ hX₁ hX₂ hκ₁ hκ₂ sigma Φ hΦ H hH ℓ hℓ hunit
  have actualComparison :
      ∃ E : rationalEllAdicCohomology ℓ (Limits.pullback (A₂.hom ≫ (j₂ ≫ c₂)) b) 1 ≃ₗ[ℚ_[ℓ]]
          rationalEllAdicCohomology ℓ (Limits.pullback (A₁.hom ≫ (j₁ ≫ c₁)) b) 1,
        ∀ a, E (rationalEllAdicFrobenius ℓ k κ A₂.left 1 a) =
          rationalEllAdicFrobenius ℓ k κ A₁.left 1 (E a) := by
    with_reducible exact coverComparison
  obtain ⟨E, hE⟩ := actualComparison
  have hcard := rationalPointCount_eq_of_equivariant k κ ℓ p A₂.left A₁.left hℓp E hE
  let P₁ := SchemeHomOver (𝟙 (Spec (.of k))) (A₁.left ↘ Spec (.of k))
  let P₂ := SchemeHomOver (𝟙 (Spec (.of k))) (A₂.left ↘ Spec (.of k))
  have : CompactSpace A₁.left := QuasiCompact.compactSpace_of_compactSpace
    (A₁.left ↘ Spec (.of k))
  have : CompactSpace A₂.left := QuasiCompact.compactSpace_of_compactSpace
    (A₂.left ↘ Spec (.of k))
  have : Finite P₁ := finite_rationalPoints k A₁.left (A₁.left ↘ Spec (.of k))
  have : Finite P₂ := finite_rationalPoints k A₂.left (A₂.left ↘ Spec (.of k))
  have h₁ : Nonempty P₁ ↔ 0 < Nat.card P₁ :=
    ⟨fun h => Nat.card_pos_iff.mpr ⟨h, inferInstance⟩, fun h => (Nat.card_pos_iff.mp h).1⟩
  have h₂ : Nonempty P₂ ↔ 0 < Nat.card P₂ :=
    ⟨fun h => Nat.card_pos_iff.mpr ⟨h, inferInstance⟩, fun h => (Nat.card_pos_iff.mp h).1⟩
  change Nonempty P₁ ↔ Nonempty P₂
  rw [h₁, h₂, hcard]

end FirstCoverPoints

end AnabelianGeometry.FiniteField
