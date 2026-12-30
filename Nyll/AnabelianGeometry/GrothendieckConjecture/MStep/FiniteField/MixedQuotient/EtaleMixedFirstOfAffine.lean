/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.MixedAffineCurveReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstRealization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SchemeIsoFieldSourcePath
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient

/-! # Full étale first action supplied by the three-puncture reconstruction -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂

/-- The existing affine reconstruction retains the original fields and closed
points. In particular its path realizes the full étale first action. -/
theorem etaleMixedFirstRealization_of_affine
    (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hp : (p : ℕ) ∈ sigma)
    (hpq : (p : ℕ) ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (hhyper₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
    (hhyper₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
    (hthree : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁)) :
    EtaleMixedFirstRealization k κ c₁ c₂ j₁ j₂ η₁ η₂ sigma e he := by
  obtain ⟨Φ, τ, _, v, u, hsource, a, ha, hv, hu, _, hgeom, b, hb⟩ :=
    finiteField_mixed_reconstruction k κ c₁ c₂ j₁ j₂
      sigma p hp (ringChar k) hpq e he hhyper₁ hhyper₂ hthree
  obtain ⟨s, hs⟩ := exists_schemeIsoFieldSource_path u Φ a ha hsource
  refine ⟨τ, v, u, hu, hv, ?_, s, ?_, b, ?_⟩
  · rw [Category.assoc j₂ c₂, ← Category.assoc u.hom j₂, hu, Category.assoc, hv]
  · intro g
    have hx : arithmeticFirstMk (π₁).toMonoidHom.ker g.val ∈
        (arithmeticFirstProjection π₁).toMonoidHom.ker :=
      (arithmeticFirstProjection_apply_mk π₁ g.val).trans g.property
    exact (congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker) (hs g.val)).trans
      (hgeom ⟨_, hx⟩).symm
  · intro g
    exact (congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker) (hs g)).trans
      (hb (arithmeticFirstMk (π₁).toMonoidHom.ker g))

end AnabelianGeometry.FiniteField
