/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Mathlib.SetTheory.Cardinal.NatCard
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RationalPointsDegreeOne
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
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology)

namespace AnabelianGeometry.FiniteField

private theorem geometricallyConnected_of_smooth_cover {k κ : Type u} [Field k] [Field κ]
    [Algebra k κ] [IsAlgClosed κ] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f]
    (hc : ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) f)) :
    GeometricallyConnected f := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Nonempty ↑(Limits.pullback (Spec.algebraMap k κ) f) := hc.toNonempty
  have : IsIntegral (Limits.pullback (Spec.algebraMap k κ) f) :=
    isIntegral_of_smooth_of_preconnectedSpace (Limits.pullback.fst (Spec.algebraMap k κ) f)
  have : GeometricallyIntegral f :=
    geometricallyIntegral_of_integral_recovered_cover (κ := κ) f (Iso.refl _)
  exact GeometricallyIrreducible.geometricallyConnected _

private theorem proper_points_of_comparison
    (k κ : Type u) [Field k] [Fintype k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [Algebra.IsAlgebraic k κ]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓp : ℓ ≠ p) :
    let _ : X.Over (Spec (.of k)) := ⟨f⟩
    let _ : Y.Over (Spec (.of k)) := ⟨g⟩
    IsProper (X ↘ Spec (.of k)) → IsProper (Y ↘ Spec (.of k)) →
    SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) →
    SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k)) →
    ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) f) →
    ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) g) →
    (∃ e : rationalEllAdicCohomology ℓ (Limits.pullback g (Spec.algebraMap k κ)) 1 ≃ₗ[ℚ_[ℓ]]
        rationalEllAdicCohomology ℓ (Limits.pullback f (Spec.algebraMap k κ)) 1,
      ∀ a, e (finiteFieldFrobeniusRationalEllAdicCohomology k κ Y ℓ 1 a) =
        finiteFieldFrobeniusRationalEllAdicCohomology k κ X ℓ 1 (e a)) →
    (Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) f) ↔
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) g)) := by
  rintro overX overY px py sx sy hx hy ⟨e, he⟩
  have : GeometricallyConnected (X ↘ Spec (.of k)) :=
    geometricallyConnected_of_smooth_cover (κ := κ) (X ↘ Spec (.of k)) hx
  have : GeometricallyConnected (Y ↘ Spec (.of k)) :=
    geometricallyConnected_of_smooth_cover (κ := κ) (Y ↘ Spec (.of k)) hy
  have hcard : Nat.card (SchemeHomOver (𝟙 (Spec (.of k))) g) =
      Nat.card (SchemeHomOver (𝟙 (Spec (.of k))) f) :=
    rationalPointCount_eq_of_equivariant k κ ℓ p Y X hℓp e he
  have : Finite (SchemeHomOver (𝟙 (Spec (.of k))) f) :=
    Stacks.EtaleCohomology.finite_rationalPoints (X ↘ Spec (.of k))
  have : Finite (SchemeHomOver (𝟙 (Spec (.of k))) g) :=
    Stacks.EtaleCohomology.finite_rationalPoints (Y ↘ Spec (.of k))
  rw [← Finite.card_pos_iff, ← Finite.card_pos_iff, hcard]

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
  have proper₁ : IsProper (A₁.left ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (A₁.hom ≫ (j₁ ≫ c₁)))
  have : IsProper (j₂ ≫ c₂) := inferInstance
  have proper₂ : IsProper (A₂.left ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (A₂.hom ≫ (j₂ ≫ c₂)))
  have : SmoothOfRelativeDimension 1 (j₁ ≫ c₁) :=
    smoothOfRelativeDimension_comp 0 1 j₁ c₁
  have : SmoothOfRelativeDimension 1 (j₂ ≫ c₂) :=
    smoothOfRelativeDimension_comp 0 1 j₂ c₂
  have smooth₁ : SmoothOfRelativeDimension 1 (A₁.left ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_comp 0 1 A₁.hom (j₁ ≫ c₁)
  have smooth₂ : SmoothOfRelativeDimension 1 (A₂.left ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_comp 0 1 A₂.hom (j₂ ≫ c₂)
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have hconn₁ := connectedSpace_tameFirstCover k κ c₁ j₁ xi₁ H hH
  have hconn₂ := connectedSpace_tameFirstCover k κ c₂ j₂ xi₂ H₂ hH₂
  have hunit : IsUnit (ℓ : k) := isUnit_iff_ne_zero.mpr
    (CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : ℓ.Prime) hℓp.symm)
  let : Fintype k := Fintype.ofFinite k
  have coverComparison := exists_original_tameFirstCover_h1_frobenius_comparison
    k κ c₁ j₁ c₂ j₂ xi₁ xi₂ hX₁ hX₂ hκ₁ hκ₂ sigma Φ hΦ H hH ℓ hℓ hunit
  have points := proper_points_of_comparison k κ (X := A₁.left) (Y := A₂.left)
    (A₁.hom ≫ (j₁ ≫ c₁)) (A₂.hom ≫ (j₂ ≫ c₂)) ℓ p hℓp
    proper₁ proper₂ smooth₁ smooth₂ hconn₁ hconn₂
  have hp := points (by with_reducible exact coverComparison)
  exact hp

end FirstCoverPoints

end AnabelianGeometry.FiniteField
