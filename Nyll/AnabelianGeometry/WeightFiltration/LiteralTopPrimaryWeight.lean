module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.NativeTopPrimaryWeight

/-! # Primary weight on the literal models of two top-cover boundaries -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

variable (k E κ : Type) [baseField : Field k] [basePerfect : PerfectField k] [baseFG : Field.FG k]
  [Field E] [baseAlgebra : Algebra k E] [baseFinite : Module.Finite k E] [Field κ] [Algebra E κ]
  [IsAlgClosure E κ] [IsSepClosure E κ]
  {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
  [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
  (c₁ : C₁ ⟶ Spec (.of E)) (c₂ : C₂ ⟶ Spec (.of E)) [IsProper c₁] [IsProper c₂]
  [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
  [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  (w₁ : U₁ ⟶ Spec (.of E)) (w₂ : U₂ ⟶ Spec (.of E))

local notation "b" => Spec.algebraMap E κ
local notation "Y₁" => (Limits.pullback b w₁ : Scheme)
local notation "Y₂" => (Limits.pullback b w₂ : Scheme)

variable [IsIntegral (Limits.pullback (Spec.algebraMap E κ) w₁ : Scheme)]
  [IsIntegral (Limits.pullback (Spec.algebraMap E κ) w₂ : Scheme)]
  {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra (Limits.pullback (Spec.algebraMap E κ) w₁).functionField Ω₁]
  [Algebra (Limits.pullback (Spec.algebraMap E κ) w₂).functionField Ω₂]
  [IsSepClosure (Limits.pullback (Spec.algebraMap E κ) w₁).functionField Ω₁]
  [IsSepClosure (Limits.pullback (Spec.algebraMap E κ) w₂).functionField Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂]
  [Algebra E U₁.functionField] [Algebra E Ω₁] [IsScalarTower E U₁.functionField Ω₁]
  [Algebra E U₂.functionField] [Algebra E Ω₂] [IsScalarTower E U₂.functionField Ω₂]
  [Algebra κ Ω₁] [IsScalarTower E κ Ω₁] [Algebra κ Ω₂] [IsScalarTower E κ Ω₂]

include baseField basePerfect baseFG baseAlgebra baseFinite in
/-- The matched coefficient action identifies the primary kernels of the
literal compactification models at the given top-cover points. -/
theorem equivariantPrimary_compactificationKernel_of_literalTopBoundaryModels
    (hw₁ : j₁ ≫ c₁ = w₁) (hw₂ : j₂ ≫ c₂ = w₂)
    {L₁ L₂ : Type} [Field L₁] [Field L₂] [Algebra κ L₁] [Algebra κ L₂]
    (P₁ : CurveModel κ L₁) (P₂ : CurveModel κ L₂)
    (cP₁ : P₁.C ≅ Limits.pullback c₁ b) (cP₂ : P₂.C ≅ Limits.pullback c₂ b)
    (iP₁ : Y₁ ⟶ P₁.C) (iP₂ : Y₂ ⟶ P₂.C)
    (hcP₁ : cP₁.hom ≫ pullback.snd c₁ b = P₁.toBase)
    (hcP₂ : cP₂.hom ≫ pullback.snd c₂ b = P₂.toBase)
    (hproj₁ : iP₁ ≫ cP₁.hom ≫ pullback.fst c₁ b = pullback.snd b w₁ ≫ j₁)
    (hproj₂ : iP₂ ≫ cP₂.hom ≫ pullback.fst c₂ b = pullback.snd b w₂ ≫ j₂)
    (hbase₁ : iP₁ ≫ P₁.toBase = pullback.fst b w₁)
    (hbase₂ : iP₂ ≫ P₂.toBase = pullback.fst b w₂)
    (z₁ : Spec (.of Ω₁) ⟶ Y₁) (z₂ : Spec (.of Ω₂) ⟶ Y₂)
    (hg₁ : (Y₁).genericExtensionMorphism Ω₁ = z₁)
    (hg₂ : (Y₂).genericExtensionMorphism Ω₂ = z₂)
    (hz₁ : z₁ ≫ pullback.snd b w₁ = U₁.genericExtensionMorphism Ω₁)
    (hz₂ : z₂ ≫ pullback.snd b w₂ = U₂.genericExtensionMorphism Ω₂)
    (hκ₁ : z₁ ≫ pullback.fst b w₁ = Spec.algebraMap κ Ω₁)
    (hκ₂ : z₂ ≫ pullback.fst b w₂ = Spec.algebraMap κ Ω₂)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : E))
    (A : AbelianProPQuotient p (π₁ᵉᵗ(z₁)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(z₂)))
    (hA : ∀ s a, A (geometricPrimaryGaloisAut E κ w₁ z₁ p s a) =
      geometricPrimaryGaloisAut E κ w₂ z₂ p s (A a)) :
    ((AbelianProPQuotient.map p (fundamentalGroupHom iP₁ z₁)).toMonoidHom.ker).map
        A.toMonoidHom =
      (AbelianProPQuotient.map p (fundamentalGroupHom iP₂ z₂)).toMonoidHom.ker := by
  subst w₁
  subst w₂
  have h₁ := primaryCompactificationKernel_eq_of_literalModel c₁ j₁ P₁ cP₁ hcP₁
    iP₁ hproj₁ hbase₁ z₁ p
  have h₂ := primaryCompactificationKernel_eq_of_literalModel c₂ j₂ P₂ cP₂ hcP₂
    iP₂ hproj₂ hbase₂ z₂ p
  have ht := equivariantPrimary_compactificationKernel_of_nativeTopCharts k E κ c₁ c₂ j₁ j₂
    (j₁ ≫ c₁) (j₂ ≫ c₂) rfl rfl (coefficientModelMap b c₁ j₁) (coefficientModelMap b c₂ j₂)
    (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
    z₁ z₂ hg₁ hg₂ hz₁ hz₂ hκ₁ hκ₂ p hp A hA
  exact (congrArg (fun H => H.map A.toMonoidHom) h₁).trans (ht.trans h₂.symm)

end AnabelianGeometry.WeightFiltration
