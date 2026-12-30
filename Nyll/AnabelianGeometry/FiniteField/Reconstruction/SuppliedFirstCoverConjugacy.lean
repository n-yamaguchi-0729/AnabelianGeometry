/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.SuppliedClosureMarkedTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverClosureComparison
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient

/-! # The original first decomposition groups in a supplied separable closure -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ]
  {X U : Scheme} [IsIntegral U] [IsNormalIntegral U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω₀" => SeparableClosure U.functionField
local notation "π₀" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω₀)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "P₀" => ArithmeticFirstQuotient
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₀))
local notation "P" => ArithmeticFirstQuotient
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))

/-- The actual closure change preserves the arithmetic marking, original centers
and stabilizers of all normalization points simultaneously. -/
theorem exists_firstCoverClosureComparison :
    ∃ (α : P₀ ≃ₜ* P)
      (A : FirstCoverNormalizationPoint j Ω₀ π₀ ≃ FirstCoverNormalizationPoint j Ω π),
      (∀ g, arithmeticFirstProjection π (α g) = arithmeticFirstProjection π₀ g) ∧
      (∀ x, firstCoverNormalizationBase j Ω π (A x) = firstCoverNormalizationBase j Ω₀ π₀ x) ∧
      ∀ x, (MulAction.stabilizer P₀ x).map α.toMonoidHom = MulAction.stabilizer P (A x) := by
  let p := U.fromSpecStalk (genericPoint U)
  let a := IsSepClosure.equiv F Ω₀ Ω
  let T := fieldSourceClosureGroupEquiv p a
  let α := arithmeticFirstCongr (π₀).toMonoidHom.ker (π).toMonoidHom.ker T
    (fieldSourceClosureGroupEquiv_geometricKernel k κ (j ≫ c) p a)
  have hα (σ : Gal(Ω₀/F)) :
      α (firstNormalizationGaloisMap Ω₀ π₀ σ) =
        firstNormalizationGaloisMap Ω π (AlgEquiv.autCongr a σ) := by
    have hs := DFunLike.congr_fun
      (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω₀) σ
    have ht := DFunLike.congr_fun
      (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω)
      (AlgEquiv.autCongr a σ)
    exact congrArg (arithmeticFirstMk (π).toMonoidHom.ker)
      ((congrArg T hs).trans ((fieldSourceClosureGroupEquiv_galois p a σ).trans ht.symm))
  let A := firstCoverClosureEquiv j a π₀ π α.toMulEquiv hα
  refine ⟨α, A, ?_, firstCoverClosureEquiv_base j a π₀ π α.toMulEquiv hα, ?_⟩
  · intro g
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (π₀).toMonoidHom.ker) g
    exact fieldSourceClosureGroupEquiv_arithmetic k κ (j ≫ c) p a t
  · intro x
    ext y
    obtain ⟨t, rfl⟩ := α.surjective y
    have hs : A (t • x) = α t • A x := firstCoverClosureEquiv_smul j a π₀ π α.toMulEquiv hα t x
    constructor
    · rintro ⟨g, hg, h⟩
      obtain rfl := α.injective h
      exact MulAction.mem_stabilizer_iff.mpr
        (hs.symm.trans (congrArg A (MulAction.mem_stabilizer_iff.mp hg)))
    · intro h
      exact ⟨t, MulAction.mem_stabilizer_iff.mpr
        (A.injective (hs.trans (MulAction.mem_stabilizer_iff.mp h))), rfl⟩

end AnabelianGeometry.FiniteField
