module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MatchedGeometricPrimaryWeight
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality

/-! # The primary compactification kernels on native top-cover charts -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- The chart kernel is the coefficient-pullback kernel when the chart
retains the two literal projections. -/
theorem primaryCompactificationKernel_eq_of_chartProjections
    {S' S C U : Scheme} (b : S' ⟶ S) (c : C ⟶ S) (j : U ⟶ C)
    (i : Limits.pullback b (j ≫ c) ⟶ Limits.pullback b c)
    (hfst : i ≫ pullback.fst b c = pullback.fst b (j ≫ c))
    (hsnd : i ≫ pullback.snd b c = pullback.snd b (j ≫ c) ≫ j)
    {Ω : Type} [Field Ω] (z : Spec (.of Ω) ⟶ Limits.pullback b (j ≫ c))
    (p : ℕ) [Fact p.Prime] :
    (AbelianProPQuotient.map p (fundamentalGroupHom i z)).toMonoidHom.ker =
      (AbelianProPQuotient.map p
        (fundamentalGroupHom (coefficientModelMap b c j) z)).toMonoidHom.ker := by
  have hi : i = coefficientModelMap b c j := Limits.pullback.hom_ext
    (hfst.trans (Limits.pullback.lift_fst _ _ _).symm)
    (hsnd.trans (Limits.pullback.lift_snd _ _ _).symm)
  exact congrArg (fun t => (AbelianProPQuotient.map p (fundamentalGroupHom t z)).toMonoidHom.ker) hi

/-- The literal compactification model of the native chart gives the same
primary kernel on the original point. -/
theorem primaryCompactificationKernel_eq_of_topBoundaryModel
    {X C C' : Scheme} (i : X ⟶ C) (i' : X ⟶ C') (e : C' ≅ C)
    (he : i' ≫ e.hom = i) {Ω : Type} [Field Ω] (z : Spec (.of Ω) ⟶ X)
    (p : ℕ) [Fact p.Prime] :
    (AbelianProPQuotient.map p (fundamentalGroupHom i' z)).toMonoidHom.ker =
      (AbelianProPQuotient.map p (fundamentalGroupHom i z)).toMonoidHom.ker :=
  (primaryCompactificationKernel_eq_of_postcomp_iso i' e z p).symm.trans
    (congrArg (fun t => (AbelianProPQuotient.map p (fundamentalGroupHom t z)).toMonoidHom.ker) he)

section MatchedCharts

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
/-- The arithmetic-equivariant comparison preserves the compactification
kernels at the original top-cover chart points. -/
theorem equivariantPrimary_compactificationKernel_of_nativeTopCharts
    (hw₁ : j₁ ≫ c₁ = w₁) (hw₂ : j₂ ≫ c₂ = w₂)
    (i₁ : Y₁ ⟶ Limits.pullback b c₁) (i₂ : Y₂ ⟶ Limits.pullback b c₂)
    (hf₁ : i₁ ≫ pullback.fst b c₁ = pullback.fst b w₁)
    (hf₂ : i₂ ≫ pullback.fst b c₂ = pullback.fst b w₂)
    (hs₁ : i₁ ≫ pullback.snd b c₁ = pullback.snd b w₁ ≫ j₁)
    (hs₂ : i₂ ≫ pullback.snd b c₂ = pullback.snd b w₂ ≫ j₂)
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
    ((AbelianProPQuotient.map p (fundamentalGroupHom i₁ z₁)).toMonoidHom.ker).map
        A.toMonoidHom =
      (AbelianProPQuotient.map p (fundamentalGroupHom i₂ z₂)).toMonoidHom.ker := by
  subst w₁
  subst w₂
  have hi₁ := primaryCompactificationKernel_eq_of_chartProjections b c₁ j₁ i₁ hf₁ hs₁ z₁ p
  have hi₂ := primaryCompactificationKernel_eq_of_chartProjections b c₂ j₂ i₂ hf₂ hs₂ z₂ p
  subst z₁
  subst z₂
  exact (congrArg (fun H => H.map A.toMonoidHom) hi₁).trans
    ((equivariantPrimary_compactificationKernel_of_finite_extension k E κ c₁ c₂ j₁ j₂
      p hp hz₁ hz₂ hκ₁ hκ₂ A hA).trans hi₂.symm)

end MatchedCharts

end AnabelianGeometry.WeightFiltration
