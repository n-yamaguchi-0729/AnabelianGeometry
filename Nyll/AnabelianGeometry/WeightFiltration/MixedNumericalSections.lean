module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedArithmeticBasePoint
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticNumericalInvariants

/-!
# Mixed numerical reconstruction at arbitrary original base points

The literal-model setup is reused from the existing arithmetic numerical proof. The new
input is only the specified marked full-Sigma mixed map; its proved geometric Galois
equivariance replaces the full-group isomorphism. Compactification sections remain explicit
here for the next descent step.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups NeronModelInfra
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The marked mixed map at the original base points determines genus and
truncated boundary cardinality, with compactification sections supplied. -/
theorem markedMixed_geometricGenus_and_boundaryCard_of_sections
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme}
    [CompactSpace U₁] [QuasiSeparatedSpace U₁]
    [CompactSpace U₂] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (ε₁ : SchemeHomOver (𝟙 (Spec (.of k))) c₁)
    (ε₂ : SchemeHomOver (𝟙 (Spec (.of k))) c₂)
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (xi₁ : Spec (.of Ω₁) ⟶ U₁) (xi₂ : Spec (.of Ω₂) ⟶ U₂)
    (sigma : Set ℕ) :
    let p₁ := arithmeticFundamentalGroupHom k κ (i₁ ≫ c₁) xi₁
    let p₂ := arithmeticFundamentalGroupHom k κ (i₂ ≫ c₂) xi₂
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
  intro p₁ p₂ e he j₁ j₂ B₁ B₂
  classical
  let : Nonempty U₁ := ⟨xi₁ (Classical.choice (inferInstance : Nonempty (Spec (.of Ω₁))))⟩
  let : Nonempty U₂ := ⟨xi₂ (Classical.choice (inferInstance : Nonempty (Spec (.of Ω₂))))⟩
  let : Surjective (i₁ ≫ c₁) := ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  let : Surjective (i₂ ≫ c₂) := ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  let : GeometricallyIntegral (i₁ ≫ c₁) :=
    GeometricallyIntegral.comp_of_isOpenImmersion i₁ c₁
  let : GeometricallyIntegral (i₂ ≫ c₂) :=
    GeometricallyIntegral.comp_of_isOpenImmersion i₂ c₂
  have : GeometricallyConnected (i₁ ≫ c₁) :=
    GeometricallyIrreducible.geometricallyConnected (i₁ ≫ c₁)
  have : GeometricallyConnected (i₂ ≫ c₂) :=
    GeometricallyIrreducible.geometricallyConnected (i₂ ≫ c₂)
  let φ := specMap k κ
  let Y₁ := Limits.pullback φ (i₁ ≫ c₁)
  let Y₂ := Limits.pullback φ (i₂ ≫ c₂)
  let : IsIntegral Y₁ :=
    IsIntegral.of_isIso (Limits.pullbackSymmetry (i₁ ≫ c₁) φ).hom
  let : IsIntegral Y₂ :=
    IsIntegral.of_isIso (Limits.pullbackSymmetry (i₂ ≫ c₂) φ).hom
  let : CompactSpace Y₁ := inferInstance
  let : CompactSpace Y₂ := inferInstance
  let O₁ := SeparableClosure Y₁.functionField
  let O₂ := SeparableClosure Y₂.functionField
  let : IsSepClosed O₁ := IsSepClosure.sep_closed Y₁.functionField
  let : IsSepClosed O₂ := IsSepClosure.sep_closed Y₂.functionField
  let x₁ := Y₁.genericExtensionMorphism O₁
  let x₂ := Y₂.genericExtensionMorphism O₂
  obtain ⟨A, hA⟩ := exists_geometricAbelianEquiv_equivariant_of_markedMixed
    k κ (i₁ ≫ c₁) (i₂ ≫ c₂) xi₁ xi₂ x₁ x₂ sigma e he
  exact equivariantGeometricAbelianization_geometricGenus_and_boundaryCard_of_fg_sections
    k κ c₁ c₂ i₁ i₂ ε₁ ε₂ A hA

end AnabelianGeometry.WeightFiltration
