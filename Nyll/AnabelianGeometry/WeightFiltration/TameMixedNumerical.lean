module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricAction
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.TameMixedCharZero
public import Nyll.AnabelianGeometry.WeightFiltration.FinitelyGeneratedNumericalInvariants

/-!
# Numerical invariants from the original marked tame mixed isomorphism

The input is the actual tame arithmetic mixed quotient, for the unchanged set Sigma. The
canonical characteristic-zero restriction comparison gives the etale mixed map, whose first
quotient supplies the Galois-equivariant geometric abelianization. The existing
intrinsic-weight and residue proofs then recover the genus and the truncated boundary
cardinality.

This endpoint still uses rational sections of the compactifications and does not distinguish
zero from one puncture. These restrictions are explicit; no boundary-preservation assumption
or full arithmetic-group lift is used.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma NeronModelInfra
open AnabelianGeometry.ArithmeticIsomorphisms EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

section

variable (k κ : Type) [Field k] [CharZero k] [Field.FG k]
  [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
  {C₁ C₂ U₁ U₂ : Scheme}
  [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
  [CompactSpace U₁] [QuasiSeparatedSpace U₁]
  [CompactSpace U₂] [QuasiSeparatedSpace U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
  [IsIntegral (Limits.pullback (specMap k κ) (i₁ ≫ c₁))]
  [IsIntegral (Limits.pullback (specMap k κ) (i₂ ≫ c₂))]
  {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra (Limits.pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
  [Algebra (Limits.pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
  [IsSepClosure (Limits.pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
  [IsSepClosure (Limits.pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
  (ε₁ : SchemeHomOver (𝟙 (Spec (.of k))) c₁)
  (ε₂ : SchemeHomOver (𝟙 (Spec (.of k))) c₂)
  (sigma : Set ℕ)

local notation "x₁" =>
  Scheme.genericExtensionMorphism (Limits.pullback (specMap k κ) (i₁ ≫ c₁)) Ω₁
local notation "x₂" =>
  Scheme.genericExtensionMorphism (Limits.pullback (specMap k κ) (i₂ ≫ c₂)) Ω₂
local notation "z₁" => x₁ ≫ Limits.pullback.snd (specMap k κ) (i₁ ≫ c₁)
local notation "z₂" => x₂ ≫ Limits.pullback.snd (specMap k κ) (i₂ ≫ c₂)
local notation "τ₁" => tameArithmeticProjectionOfCharZero k κ c₁ i₁ z₁
local notation "τ₂" => tameArithmeticProjectionOfCharZero k κ c₂ i₂ z₂

include ε₁ ε₂ in
/-- The original marked tame mixed map determines the genus and the boundary
count minus one. If both boundaries are nonempty or one has at least two
points, it determines the actual boundary count. -/
theorem tameMarkedMixed_geometricGenus_and_boundaryCard_of_sections :
    let p₁ := τ₁
    let p₂ := τ₂
    ∀ (e : ArithmeticQuotient sigma p₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma p₂.toMonoidHom.ker)
      (_he : ∀ γ, arithmeticProjection sigma p₂ (e γ) = arithmeticProjection sigma p₁ γ),
    let j₁ := coefficientModelMap (specMap k κ) c₁ i₁ ≫
      (Limits.pullbackSymmetry (specMap k κ) c₁).hom
    let j₂ := coefficientModelMap (specMap k κ) c₂ i₂ ≫
      (Limits.pullbackSymmetry (specMap k κ) c₂).hom
    let B₁ := {x : closedPoints (Limits.pullback c₁ (specMap k κ) : Scheme) |
      x.val ∉ Set.range j₁}
    let B₂ := {x : closedPoints (Limits.pullback c₂ (specMap k κ) : Scheme) |
      x.val ∉ Set.range j₂}
    geometricGenus k c₁ = geometricGenus k c₂ ∧
      (Nat.card B₁ - 1 = Nat.card B₂ - 1) ∧
      ((0 < Nat.card B₁ ∧ 0 < Nat.card B₂) ∨
        2 ≤ Nat.card B₁ ∨ 2 ≤ Nat.card B₂ → Nat.card B₁ = Nat.card B₂) := by
  intro p₁ p₂ e he
  let E := etaleMixedEquivOfTameCharZero k κ c₁ c₂ i₁ i₂ z₁ z₂ sigma e
  have hE : ∀ γ,
      arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (i₂ ≫ c₂) z₂)
          (E γ) =
        arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (i₁ ≫ c₁) z₁) γ :=
    etaleMixedEquivOfTameCharZero_over_base k κ c₁ c₂ i₁ i₂ z₁ z₂ sigma e he
  let A := geometricAbelianEquivOfMixed k κ (i₁ ≫ c₁) (i₂ ≫ c₂) x₁ x₂ sigma E hE
  exact equivariantGeometricAbelianization_geometricGenus_and_boundaryCard_of_fg_sections
    k κ c₁ c₂ i₁ i₂ ε₁ ε₂ A
    (geometricAbelianEquivOfMixed_equivariant
      k κ (i₁ ≫ c₁) (i₂ ≫ c₂) x₁ x₂ sigma E hE)

end

end AnabelianGeometry.WeightFiltration
