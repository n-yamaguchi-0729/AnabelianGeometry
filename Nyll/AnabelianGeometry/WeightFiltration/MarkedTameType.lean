module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.GaloisCohomology.FieldTheory.PerfectFinitelyGenerated
public import Nyll.AnabelianGeometry.WeightFiltration.TameMarkedCharacteristicZero
public import Nyll.AnabelianGeometry.WeightFiltration.TameMarkedFiniteField
public import Nyll.AnabelianGeometry.WeightFiltration.TameMarkedTypeComparison

/-! # Hyperbolic type from the marked quotient -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory
open AnabelianGeometry.FiniteField EtaleFundamentalGroups.Tame
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- The original marked mixed arithmetic isomorphism preserves hyperbolicity and recovers the
ordered pair of genus and number of geometric boundary points in the hyperbolic case. -/
theorem tameMarked_hyperbolic_iff_and_type
    (k κ : Type) [Field k] [PerfectField k] [Field.FG k] [Field κ] [Algebra k κ]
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
    (hprime : ∃ p ∈ sigma, p.Prime ∧ IsUnit (p : k)) :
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
  obtain ⟨p, hp, hprime, hpk⟩ := hprime
  let : Fact p.Prime := ⟨hprime⟩
  have hnum : g₁ = g₂ ∧ r₁ - 1 = r₂ - 1 := by
    obtain ⟨q, hq⟩ := CharP.exists k
    by_cases hq0 : q = 0
    · subst q
      let : CharP k 0 := hq
      let : CharZero k := CharP.charP_to_charZero k
      let : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
      exact tameMarked_geometricGenus_and_truncatedBoundary_of_charZero
        k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma sigma' p (hsubset hp) Φ hΦ
    · let : CharP k q := hq
      let : Fact q.Prime := ⟨(CharP.char_is_prime_or_zero k q).resolve_right hq0⟩
      let : Finite k := FieldTheory.finite_of_perfect_fg_charP k q
      exact tameMarked_geometricGenus_and_truncatedBoundary_of_finiteField
        k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma sigma' p (hsubset hp) hpk Φ hΦ
  obtain ⟨hh, ht⟩ := tameMarked_hyperbolic_iff_and_type_of_truncated_boundary
    k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma sigma' hsubset p hp hpk Φ hΦ hnum.1 hnum.2
  exact ⟨hh, fun h => Prod.ext (ht h).1 (ht h).2⟩

end AnabelianGeometry.WeightFiltration
