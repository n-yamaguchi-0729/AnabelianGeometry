/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedFirstCenterComparison
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedBasePointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedClosedPointReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.MixedAffineCurveReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFieldRealization
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality

/-! # The original affine reconstruction statement from the intrinsic closed-center criterion -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open TopologicalSpace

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

/-- On affine curves the decomposition criterion recovers the original
closed-point correspondence, so the field, closure and first actions give
the full prior statement even for one or two geometric boundary points. -/
theorem finiteFieldMixedReconstructionStatement_of_fieldRealization
    (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hp : (p : ℕ) ∈ sigma)
    (hpq : (p : ℕ) ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (hhyper₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
    (hhyper₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
    (hreal : EtaleMixedFieldRealization k κ c₁ c₂ j₁ j₂ sigma e he) :
    finiteFieldMixedReconstructionStatement k κ c₁ c₂ j₁ j₂ sigma p hp (ringChar k)
      hpq e he hhyper₁ hhyper₂ := by
  unfold finiteFieldMixedReconstructionStatement
  intro alg₁ cl₁ tower₁ alg₂ cl₂ tower₂ E C
  have : Surjective (j₁ ≫ c₁) :=
    ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
  have : Surjective (j₂ ≫ c₂) :=
    ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
  have : GeometricallyIntegral (j₁ ≫ c₁) := GeometricallyIntegral.comp_of_isOpenImmersion j₁ c₁
  have : GeometricallyIntegral (j₂ ≫ c₂) := GeometricallyIntegral.comp_of_isOpenImmersion j₂ c₂
  have : GeometricallyConnected (j₁ ≫ c₁) := GeometricallyIrreducible.geometricallyConnected _
  have : GeometricallyConnected (j₂ ≫ c₂) := GeometricallyIrreducible.geometricallyConnected _
  obtain ⟨Φ, τ, hΦ, v, u, hsource, a, ha, hv, hu, hcenters, hgeom, b, hb⟩ := hreal
  refine ⟨Φ, τ, hΦ, v, u, hsource, a, ha, hv, hu, ?_, hgeom, b, hb⟩
  intro x
  apply (hcenters x (C x)).mp
  obtain ⟨z, hz⟩ := firstCoverClosedPointBase_surjective j₁ Ω₁ π₁ x
  let F := firstCoverClosedPointEquivOfMarkedSigma k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
    sigma p hp (ringChar k) hpq e he hhyper₁ hhyper₂
  have hC : C (firstCoverClosedPointBase j₁ Ω₁ π₁ z) =
      firstCoverClosedPointBase j₂ Ω₂ π₂ (F z) :=
    closedBaseEquivOfMarkedSigma_base k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
      sigma p hp (ringChar k) hpq e he hhyper₁ hhyper₂ z
  rw [hz] at hC
  refine ⟨z.val, (F z).val, congrArg Subtype.val hz, congrArg Subtype.val hC.symm, ?_⟩
  exact firstCoverClosedPointMapOfMarkedSigma_decomposition k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
    sigma p hp (ringChar k) hpq e he hhyper₁ hhyper₂ z

end AnabelianGeometry.FiniteField
