/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.LinearEquivSectionsBaseChange
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange

/-! # Naturality of chart sections after scalar extension -/

public section

universe u
open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-- A square of extended modules commutes if it does on the original sections. -/
theorem extension_square {R A P Q P' Q' : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup P'] [Module A P'] [AddCommGroup Q'] [Module A Q']
    (r : P →ₗ[R] Q) (r' : P' →ₗ[A] Q') (e : A ⊗[R] P ≃ₗ[A] P') (f : A ⊗[R] Q ≃ₗ[A] Q')
    (h : ∀ m, f (1 ⊗ₜ[R] r m) = r' (e (1 ⊗ₜ[R] m))) :
    ∀ x, f (r.baseChange A x) = r' (e x) := by
  suffices eq : f.toLinearMap.comp (r.baseChange A) = r'.comp e.toLinearMap from
    fun x => DFunLike.congr_fun eq x
  let : Module R Q' := Module.compHom Q' (algebraMap R A)
  have : IsScalarTower R A Q' := IsScalarTower.of_compHom R A Q'
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  have factor : a ⊗ₜ[R] m = a • ((1 : A) ⊗ₜ[R] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [factor, map_smul, map_smul]
  apply congrArg (a • ·)
  rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.comp_apply]
  exact h m

theorem exists_sectionsOf_baseChange_equiv_of_locallyTrivial
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (A : Type u) [CommRing A] [Algebra R A] :
    ∃ (e0 : A ⊗[R] (𝒱.sectionsOf c M).M0 ≃ₗ[A]
          ((𝒱.pullback c A).sectionsOf (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap
              R A))
            ((Scheme.Modules.pullback (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap
                R A))).obj M)).M0)
      (e1 : A ⊗[R] (𝒱.sectionsOf c M).M1 ≃ₗ[A]
          ((𝒱.pullback c A).sectionsOf (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap
              R A))
            ((Scheme.Modules.pullback (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap
                R A))).obj M)).M1)
      (e01 : A ⊗[R] (𝒱.sectionsOf c M).M01 ≃ₗ[A]
          ((𝒱.pullback c A).sectionsOf (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap
              R A))
            ((Scheme.Modules.pullback (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap
                R A))).obj M)).M01),
      (∀ x, e01 (((𝒱.sectionsOf c M).r0.baseChange A) x) =
        ((𝒱.pullback c A).sectionsOf (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R
              A))).obj M)).r0
            (e0 x)) ∧
      (∀ x, e01 (((𝒱.sectionsOf c M).r1.baseChange A) x) =
        ((𝒱.pullback c A).sectionsOf (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R
              A))).obj M)).r1
            (e1 x)) ∧
      (∀ m : (𝒱.sectionsOf c M).M0, e0 ((1 : A) ⊗ₜ[R] m) =
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app
              𝒱.U0).hom m) ∧
      (∀ m : (𝒱.sectionsOf c M).M1, e1 ((1 : A) ⊗ₜ[R] m) =
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app
              𝒱.U1).hom m) ∧
      (∀ m : (𝒱.sectionsOf c M).M01, e01 ((1 : A) ⊗ₜ[R] m) =
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app (𝒱.U0
              ⊓ 𝒱.U1)).hom m) := by
  let p := Limits.pullback.fst c (specMap R A)
  let S := 𝒱.sectionsOf c M
  let T := (𝒱.pullback c A).sectionsOf (Limits.pullback.snd c (specMap R A))
    ((Scheme.Modules.pullback p).obj M)
  have chart (U : X.Opens) (hU : IsAffineOpen U) :=
    Scheme.Modules.exists_linearEquiv_sections_baseChange_of_locallyTrivial c M htriv U hU A
  obtain ⟨left, hl⟩ := chart 𝒱.U0 𝒱.isAffineOpen_U0
  obtain ⟨right, hr⟩ := chart 𝒱.U1 𝒱.isAffineOpen_U1
  obtain ⟨overlap, ho⟩ := chart _ 𝒱.isAffineOpen_inf
  refine ⟨left, right, overlap, extension_square S.r0 T.r0 left overlap ?_,
    extension_square S.r1 T.r1 right overlap ?_, hl, hr, ho⟩
  · intro m
    erw [ho, hl]
    exact ConcreteCategory.congr_hom
      (Stacks.Cech.map_comp_pullbackSections' p M (homOfLE (inf_le_left :
        𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0))) m
  · intro m
    erw [ho, hr]
    exact ConcreteCategory.congr_hom
      (Stacks.Cech.map_comp_pullbackSections' p M (homOfLE (inf_le_right :
        𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1))) m

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
