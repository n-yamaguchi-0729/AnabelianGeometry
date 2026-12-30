/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfBaseChangeEquiv
public import Mathlib.Util.WithWeakNamespace
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! # Scalar extension of two-chart cohomology

A single square of differentials gives both comparisons. The kernel
comparison records the coordinates of a pulled back global section.
-/

@[expose] public section

universe u

open CategoryTheory TensorProduct

/-- Identify the base change of the cokernel with the cokernel after base change. -/
noncomputable def LinearMap.cokernelBaseChangeEquiv
    {R : Type*} [CommRing R] {C₀ C₁ : Type*}
    [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
    (d : C₀ →ₗ[R] C₁) (A : Type*) [CommRing A] [Algebra R A] :
    ((A ⊗[R] C₁) ⧸ LinearMap.range (d.baseChange A)) ≃ₗ[A]
      A ⊗[R] (C₁ ⧸ LinearMap.range d) := by
  have sameRange : LinearMap.range (d.baseChange A) =
      LinearMap.range (d.range.subtype.baseChange A) :=
    Submodule.restrictScalars_injective R _ _ (d.lTensor_range A)
  exact (Submodule.quotEquivOfEq _ _ sameRange).trans
    (AlgebraTensorModule.tensorQuotientEquiv (R := R) A R A d.range).symm

namespace TwoChartCech.Sections

theorem compare_after_extension
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {U : Cover.{u, u} R} {V : Cover.{u, u} A}
    (S : Sections.{u, u, u} U) (T : Sections.{u, u, u} V)
    (l : A ⊗[R] S.M0 ≃ₗ[A] T.M0) (r : A ⊗[R] S.M1 ≃ₗ[A] T.M1)
    (b : A ⊗[R] S.M01 ≃ₗ[A] T.M01)
    (left : ∀ x, b (S.r0.baseChange A x) = T.r0 (l x))
    (right : ∀ x, b (S.r1.baseChange A x) = T.r1 (r x)) :
    ∃ H : LinearMap.ker (S.cechDiff.baseChange A) ≃ₗ[A] T.H0,
      (∀ v : S.H0, (H (kerBaseChangeHom S.cechDiff A (1 ⊗ₜ[R] v))).val =
        (l (1 ⊗ₜ[R] v.val.1), r (1 ⊗ₜ[R] v.val.2))) ∧
      Nonempty (T.H1 ≃ₗ[A] A ⊗[R] S.H1) := by
  let E := (TensorProduct.prodRight R A A S.M0 S.M1).trans (l.prodCongr r)
  have square : b.toLinearMap ∘ₗ S.cechDiff.baseChange A = T.cechDiff ∘ₗ E.toLinearMap := by
    apply LinearMap.ext
    apply AlgebraicGeometry.Scheme.TwoAffineOpenCover.extension_square S.cechDiff T.cechDiff E b
    intro v
    have hl := left ((1 : A) ⊗ₜ[R] v.1)
    have hr := right ((1 : A) ⊗ₜ[R] v.2)
    rw [LinearMap.baseChange_tmul] at hl hr
    simp only [E, S.cechDiff_apply, T.cechDiff_apply, tmul_sub, map_sub, hl, hr,
      LinearEquiv.trans_apply, prodRight_tmul, LinearEquiv.prodCongr_apply]
  have kernel : (LinearMap.ker (S.cechDiff.baseChange A)).map E.toLinearMap = T.H0 := by
    rw [← LinearEquiv.ker_comp b, square, LinearMap.ker_comp,
      Submodule.map_comap_eq_of_surjective E.surjective]
  have image : (LinearMap.range (S.cechDiff.baseChange A)).map b.toLinearMap =
      LinearMap.range T.cechDiff := by rw [← LinearMap.range_comp, square, LinearEquiv.range_comp]
  refine ⟨E.ofSubmodules _ _ kernel, fun v => ?_,
    ⟨(Submodule.Quotient.equiv _ _ b image).symm.trans (S.cechDiff.cokernelBaseChangeEquiv A)⟩⟩
  change E ((kerBaseChangeHom S.cechDiff A (1 ⊗ₜ[R] v)).val) = _
  rw [kerBaseChangeHom_apply_coe, LinearMap.baseChange_tmul, Submodule.subtype_apply]
  simp only [E, LinearEquiv.trans_apply, prodRight_tmul, LinearEquiv.prodCongr_apply]

end TwoChartCech.Sections

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem exists_cech_sectionsOf_baseChange_equiv_of_locallyTrivial
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (A : Type u) [CommRing A] [Algebra R A] :
    Nonempty (((𝒱.pullback c A).sectionsOf (Limits.pullback.snd c
      (Scheme.TwoAffineOpenCover.specMap R A))
        ((Scheme.Modules.pullback (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R
          A))).obj M)).H1
      ≃ₗ[A] A ⊗[R] (𝒱.sectionsOf c M).H1) ∧
    Nonempty (((𝒱.pullback c A).sectionsOf (Limits.pullback.snd c
      (Scheme.TwoAffineOpenCover.specMap R A))
        ((Scheme.Modules.pullback (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R
          A))).obj M)).H0
      ≃ₗ[A] LinearMap.ker ((𝒱.sectionsOf c M).cechDiff.baseChange A)) ∧
    (Module.Flat R A →
      Nonempty (((𝒱.pullback c A).sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A))
        ((Scheme.Modules.pullback (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R
          A))).obj M)).H0
      ≃ₗ[A] A ⊗[R] (𝒱.sectionsOf c M).H0)) := by
  let f := Limits.pullback.fst c (specMap R A)
  let g := Limits.pullback.snd c (specMap R A)
  let T := (𝒱.pullback c A).sectionsOf g ((Scheme.Modules.pullback f).obj M)
  obtain ⟨l, r, b, hl, hr, _⟩ :=
    𝒱.exists_sectionsOf_baseChange_equiv_of_locallyTrivial c M htriv A
  obtain ⟨ker, _, coker⟩ := (𝒱.sectionsOf c M).compare_after_extension T l r b hl hr
  refine ⟨coker, ⟨ker.symm⟩, fun flat => ?_⟩
  exact ⟨ker.symm.trans (LinearMap.tensorKerEquiv A A (𝒱.sectionsOf c M).cechDiff).symm⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
