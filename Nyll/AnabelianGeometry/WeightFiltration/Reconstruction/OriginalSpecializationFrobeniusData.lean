/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GenericMixedArithmeticLift
public import Nyll.AnabelianGeometry.FiniteField.PointSections.ArithmeticAbelianizationDisplacement
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCompleteDVRNativeSpecialization
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # The exact generic and residue Frobenius inputs to mixed specialization -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.Generation ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u v

/-- The inverse label of the native residue lift topologically generates
exactly the original finite-field Galois group. -/
theorem finiteField_inverseFrobenius_topologicallyGenerates
    (k κ : Type) [Field k] [Fintype k] [Field κ]
    [Algebra k κ] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ] :
    TopologicallyGenerates
      ({(FiniteField.frobeniusAlgEquivOfAlgebraic k κ)⁻¹} : Set Gal(κ/k)) := by
  unfold TopologicallyGenerates
  rw [Subgroup.closure_singleton_inv]
  exact AnabelianGeometry.FiniteField.finiteField_frobenius_topologicallyGenerates k κ

/-- The original generic arithmetic lift at the marking used for the literal
geometric comparison, expressed as conjugation inside the original kernel. -/
theorem exists_originalGenericArithmeticLift_of_marking
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
    {X : Scheme} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    (marking : TameGenericMarking k K f) (σ : Gal(K/k)) (sigma : Set ℕ) :
    let U := pullback (Spec.algebraMap k K) f
    let b := pullback.snd (Spec.algebraMap k K) f
    let Ω := SeparableClosure X.functionField
    let _ : Algebra U.functionField Ω := marking.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let F := coefficientBaseChangeIso k K f σ
    let π := arithmeticFundamentalGroupHom k K f (x ≫ b)
    let e := geometricMixedArithmeticKernelEquiv k K f x sigma
    ∀ (t : fiber (x ≫ F.hom) ≅ fiber x),
      let d := FullOuterEquiv.schemeIsoGroupEquiv x x F (pullbackFiberIso F.hom x ≪≫ t)
      ∃ a : ArithmeticQuotient sigma π.ker, arithmeticProjection sigma π a = σ⁻¹ ∧
        ∀ w, e (MixedAbelianProSigma.congr sigma d w) = MulAut.conjNormal a (e w) := by
  intro U b Ω hAlg x F π e t d
  let _ : IsSepClosure U.functionField Ω := marking.geometricClosure
  let _ : Algebra k Ω := marking.baseAlgebra
  let _ : Algebra K Ω := marking.geometricAlgebra
  let _ : IsScalarTower k K Ω := marking.coefficientTower
  have hBase : (x ≫ b) ≫ f = Spec.algebraMap k Ω :=
    (congrArg (· ≫ f) marking.overOriginal).trans marking.overBase
  obtain ⟨a, ha, hAction⟩ := exists_alignedGenericMixedArithmeticLift k K f
    x rfl marking.overCoefficient hBase
    (marking.aligned_overGeometricProjection k K f hBase) σ t sigma
  exact ⟨a, ha, fun w => Subtype.ext (hAction w)⟩

/-- Under the literal residue kernel identification the arithmetic projection
has center-free kernel as soon as the geometric mixed tame quotient does. -/
theorem center_eq_bot_of_nativeResidueKernel
    {G P : Type u} {Γ : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ] (sigma : Set ℕ)
    (π : P →ₜ* Γ) [CompactSpace π.ker] (e : G ≃ₜ* π.ker)
    (h : Subgroup.center (MixedAbelianProSigma.Quotient (G := G) sigma) = ⊥) :
    Subgroup.center (arithmeticProjection sigma π).ker = ⊥ := by
  let C := (MixedAbelianProSigma.congr sigma e).trans (arithmeticGeometricKernelEquiv sigma π)
  rw [← Subgroup.map_center_eq C.toMulEquiv, h, Subgroup.map_bot]

end AnabelianGeometry.WeightFiltration
