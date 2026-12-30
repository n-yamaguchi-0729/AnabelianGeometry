/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.AffineGeometricCurveNumerics
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.GeometricOuterMixedCongr
public import Nyll.AnabelianGeometry.WeightFiltration.TameMarkedCharZeroType
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OuterUnivMixedComparison

/-! # Full numerical type over the chosen characteristic-zero closure -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The mixed equivalence over a chosen separable closure determines the
genus and number of literal boundary points of a hyperbolic curve. This
also distinguishes no boundary from one omitted point. -/
theorem literalMixed_curveType_of_hyperbolic
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    [IsIntegral (pullback (Spec.algebraMap k K) (j ≫ c) : Scheme)]
    [IsIntegral (pullback (Spec.algebraMap k K) (i ≫ d) : Scheme)]
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime) :
    let b := Spec.algebraMap k K
    let B₁ := {z : (pullback b c : Scheme) // z ∉ Set.range (coefficientModelMap b c j)}
    let B₂ := {z : (pullback b d : Scheme) // z ∉ Set.range (coefficientModelMap b d i)}
    let p := arithmeticFundamentalGroupHom k K (j ≫ c) x
    let q := arithmeticFundamentalGroupHom k K (i ≫ d) y
    ∀ (Φ : ArithmeticQuotient sigma p.ker ≃ₜ* ArithmeticQuotient sigma q.ker),
      (∀ z, arithmeticProjection sigma q (Φ z) = arithmeticProjection sigma p z) →
      2 < 2 * geometricGenus k c + Nat.card B₁ →
      (geometricGenus k c, Nat.card B₁) = (geometricGenus k d, Nat.card B₂) := by
  intro b B₁ B₂ p q Φ hΦ hHyper
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  let : IsIntegral D := GeometricallyIntegral.isIntegral_of_subsingleton d
  let : IsAlgClosure k K := ⟨inferInstance, inferInstance⟩
  have hX : Nat.card (GeometricBoundaryPoint k K c j) = Nat.card B₁ :=
    geometricBoundaryPoint_card_eq_literalComplement k K c j
  have hY : Nat.card (GeometricBoundaryPoint k K d i) = Nat.card B₂ :=
    geometricBoundaryPoint_card_eq_literalComplement k K d i
  let pT := tameArithmeticProjection k K c j x
  let qT := tameArithmeticProjection k K d i y
  let T := OuterEquiv.transport
    (OuterEquiv.mk ((etaleToTameOverEquivOfCharZero k K c j x).mixed sigma p pT))
    (OuterEquiv.mk ((etaleToTameOverEquivOfCharZero k K d i y).mixed sigma q qT))
    (OuterEquiv.mk ⟨Φ, hΦ⟩)
  let e : OverQuotientEquiv (arithmeticProjection sigma pT).toMonoidHom
      (arithmeticProjection sigma qT).toMonoidHom := Quotient.out T
  rw [← hX] at hHyper
  rw [← hX, ← hY]
  exact (tameMarked_hyperbolic_iff_and_type_of_charZero
    k K c d j i x y sigma Set.univ (Set.subset_univ _) hPrime
    (TwoPrimeSet.outerUnivEquivOfMixed sigma pT qT e.val)
    (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma pT qT e.val e.property)).2 hHyper

end AnabelianGeometry.ArithmeticIsomorphisms
