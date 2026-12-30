module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.TameMarkedCharacteristicZero
public import Nyll.AnabelianGeometry.WeightFiltration.TameMarkedTypeComparison

/-! # Recovery of the marked curve type in characteristic zero -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory
open AnabelianGeometry.FiniteField EtaleFundamentalGroups.Tame
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- A marked mixed isomorphism preserves hyperbolicity and the ordered pair
of genus and geometric boundary count in characteristic zero. -/
theorem tameMarked_hyperbolic_iff_and_type_of_charZero
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ U₁) (x₂ : Spec (.of Ω₂) ⟶ U₂)
    (sigma sigma' : Set ℕ) (hsubset : sigma ⊆ sigma')
    (hprime : ∃ p ∈ sigma, p.Prime) :
    let a₁ := tameArithmeticProjection k κ c₁ j₁ x₁
    let a₂ := tameArithmeticProjection k κ c₂ j₂ x₂
    let P₁ := TwoPrimeSet.ArithmeticQuotient sigma sigma' a₁.toMonoidHom.ker
    let P₂ := TwoPrimeSet.ArithmeticQuotient sigma sigma' a₂.toMonoidHom.ker
    ∀ (Φ : P₁ ≃ₜ* P₂)
      (_hΦ : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' a₂ (Φ g) =
        TwoPrimeSet.arithmeticProjection sigma sigma' a₁ g),
      let g₁ := geometricGenus k c₁
      let g₂ := geometricGenus k c₂
      let r₁ := Nat.card (GeometricBoundaryPoint k κ c₁ j₁)
      let r₂ := Nat.card (GeometricBoundaryPoint k κ c₂ j₂)
      ((2 < 2 * g₁ + r₁) ↔ (2 < 2 * g₂ + r₂)) ∧
        (2 < 2 * g₁ + r₁ → (g₁, r₁) = (g₂, r₂)) := by
  intro a₁ a₂ P₁ P₂ Φ hΦ g₁ g₂ r₁ r₂
  obtain ⟨p, hp, hprime⟩ := hprime
  let : Fact p.Prime := ⟨hprime⟩
  let : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  have hpk : IsUnit (p : k) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hprime.ne_zero)
  have hn := tameMarked_geometricGenus_and_truncatedBoundary_of_charZero
    k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma sigma' p (hsubset hp) Φ hΦ
  obtain ⟨hh, ht⟩ := tameMarked_hyperbolic_iff_and_type_of_truncated_boundary
    k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma sigma' hsubset p hp hpk Φ hΦ hn.1 hn.2
  exact ⟨hh, fun h => Prod.ext (ht h).1 (ht h).2⟩

end AnabelianGeometry.WeightFiltration
