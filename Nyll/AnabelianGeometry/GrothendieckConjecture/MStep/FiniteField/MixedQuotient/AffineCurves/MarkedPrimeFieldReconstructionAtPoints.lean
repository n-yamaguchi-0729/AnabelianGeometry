/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.GenusOneTameMixed
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.TameMixedFirstAtPoints

/-! # Prime-field reconstruction on the specified arithmetic fibres -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

variable {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

/-- Prime-field reconstruction on the specified arithmetic fibres gives
the actual first-quotient comparison there. -/
theorem exists_primeField_tameMixed_at_points_of_three_or_type_one_two
    (p : ℕ) (hp : p.Prime) (hcard : Nat.card k = p)
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁ ∨
      (SmoothProperCurve.geometricGenus k c₁, Nat.card B₁) = (1, 2)) :
    let p₁ := π₁
    let p₂ := π₂
    ∀ (Φ : ArithmeticQuotient sigma p₁.ker ≃ₜ* ArithmeticQuotient sigma p₂.ker)
      (hΦ : ∀ a, arithmeticProjection sigma p₂ (Φ a) = arithmeticProjection sigma p₁ a),
    let first₁ := (arithmeticFirstMk p₁.ker).comp (tameProjection c₁ j₁ x₁)
    let first₂ := (arithmeticFirstMk p₂.ker).comp (tameProjection c₂ j₂ x₂)
    let expected := firstEquivOfMarked sigma p₁ p₂ Φ hΦ
    ∃ (T : C₁ ≅ C₂) (F : X₁ ≅ X₂),
      j₁ ≫ T.hom = F.hom ≫ j₂ ∧ T.hom ≫ c₂ = c₁ ∧ F.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁ ∧
      ∃ (s : fiber (x₁ ≫ F.hom) ≅ fiber x₂)
        (b : (arithmeticFirstProjection p₂).ker),
        ∀ u : π₁ᵉᵗ(x₁), first₂ (continuousConjAut s (fundamentalGroupHom F.hom x₁ u)) =
          b.val⁻¹ * expected (first₁ u) * b.val := by
  exact tameMixedFirstRealizationsOverBase_of_generic k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma
    (primeField_tameMixed_firstRealization_of_three_or_type_one_two
      k κ c₁ c₂ j₁ j₂ p hp hcard sigma hprime hr)

/-- Prime-field reconstruction on the specified arithmetic fibres gives
the actual first-quotient comparison there. -/
theorem exists_primeField_tameMixed_curve_isomorphism_at_points
    (p : ℕ) (hp : p.Prime) (hcard : Nat.card k = p)
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁) :
    let p₁ := π₁
    let p₂ := π₂
    ∀ (Φ : ArithmeticQuotient sigma p₁.ker ≃ₜ* ArithmeticQuotient sigma p₂.ker)
      (hΦ : ∀ a, arithmeticProjection sigma p₂ (Φ a) = arithmeticProjection sigma p₁ a),
    let first₁ := (arithmeticFirstMk p₁.ker).comp (tameProjection c₁ j₁ x₁)
    let first₂ := (arithmeticFirstMk p₂.ker).comp (tameProjection c₂ j₂ x₂)
    let expected := firstEquivOfMarked sigma p₁ p₂ Φ hΦ
    ∃ (T : C₁ ≅ C₂) (F : X₁ ≅ X₂),
      j₁ ≫ T.hom = F.hom ≫ j₂ ∧ T.hom ≫ c₂ = c₁ ∧ F.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁ ∧
      ∃ (s : fiber (x₁ ≫ F.hom) ≅ fiber x₂)
        (b : (arithmeticFirstProjection p₂).ker),
        ∀ u : π₁ᵉᵗ(x₁), first₂ (continuousConjAut s (fundamentalGroupHom F.hom x₁ u)) =
          b.val⁻¹ * expected (first₁ u) * b.val := by
  exact exists_primeField_tameMixed_at_points_of_three_or_type_one_two
    k κ c₁ c₂ j₁ j₂ x₁ x₂ p hp hcard sigma hprime (Or.inl hr)

end EtaleFundamentalGroups.Tame
