/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.MapDomain
public import StacksFrontier.RingTheory.GradedAlgebra.SymmetricAway.DegreeOneChart
import StacksFrontier.AlgebraicGeometry.RelativeProjFinitePresentation.GradedBaseChange

/-!
# Projective space under extension of coefficients

The morphism of projective spaces induced by an algebra map is a pullback of
the structural morphism. An isomorphism of graded rings identifies the
extended polynomial ring with the scalar extension before applying the
Stacks base-change theorem for `Proj`.
-/

open Stacks.AlgebraicGeometry.ProjPolyChart (coeffGradedHom)

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one irrelevant_le_map_coeffGradedHom)

@[expose] public section

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits MvPolynomial
open HomogeneousLocalization TensorProduct
open AlgebraicGeometry AlgebraicGeometry.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map
namespace AlgebraicGeometry.ProjSpace

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)
local notation "𝒜R" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "𝒜A" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
local notation "𝒯" => Stacks.ProjBaseChange.grading 𝒜R A
open Stacks.AlgebraicGeometry.ProjPolyChart (chartBaseChange chartBaseChange_chartCoord)

/-- The chart's Stacks coefficient map agrees with the transported Mathlib map. -/
theorem awayMapX_eq_awayMap (j : Fin (n + 1)) :
    chartBaseChange R n (algebraMap R A) j =
      ((show coeffGradedHom R n (algebraMap R A) (X j) = X j from
        MvPolynomial.map_X (algebraMap R A) j) ▸ Away.map (coeffGradedHom R n (algebraMap R A))
          (X j)) := by
  let f := coeffGradedHom R n (algebraMap R A)
  have compare (y : MvPolynomial (Fin (n + 1)) A) (hy : f (X j) = y) :
      HomogeneousLocalization.map f
        (P := Submonoid.powers (X j)) (Q := Submonoid.powers y) (by
          rintro _ ⟨d, rfl⟩
          exact ⟨d, by rw [map_pow, hy]⟩) =
        (hy ▸ Away.map f (X j)) := by
    subst y
    rfl
  exact compare (X j) (MvPolynomial.map_X (algebraMap R A) j)

theorem awayMapX_ratio (j k : Fin (n + 1)) :
    chartBaseChange R n (algebraMap R A) j (ratio R n j k) = ratio A n j k := by
  by_cases h : k = j
  · subst k
    simp only [ratio_self, map_one]
  · exact chartBaseChange_chartCoord R n (algebraMap R A) j ⟨k, h⟩

/-- The coefficient morphism restricts to coefficient extension on each standard affine chart. -/
theorem awayι_comp_mapX (j : Fin (n + 1)) :
    Proj.awayι 𝒜A (X j) (X_mem_one A n j) one_pos ≫ map R A n =
      Spec.map (CommRingCat.ofHom (chartBaseChange R n (algebraMap R A) j)) ≫
        Proj.awayι 𝒜R (X j) (X_mem_one R n j) one_pos := by
  unfold ProjSpace.map
  let f := coeffGradedHom R n (algebraMap R A)
  have square (y : MvPolynomial (Fin (n + 1)) A) (hy : f (X j) = y)
      (hy₁ : y ∈ 𝒜A 1) :
      Proj.awayι 𝒜A y hy₁ one_pos ≫ Proj.map f (irrelevant_le_map_coeffGradedHom R n
        (algebraMap R A)) =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map f
          (P := Submonoid.powers (X j)) (Q := Submonoid.powers y) (by
            rintro _ ⟨d, rfl⟩
            exact ⟨d, by rw [map_pow, hy]⟩))) ≫
          Proj.awayι 𝒜R (X j) (X_mem_one R n j) one_pos := by
    subst y
    exact Proj.awayι_comp_map f (irrelevant_le_map_coeffGradedHom R n (algebraMap R A)) one_pos
      (X j) (X_mem_one R n j)
  exact square (X j) (MvPolynomial.map_X (algebraMap R A) j) (X_mem_one A n j)

private def coefficientGradedHom : 𝒜R →ₐᵍ[R] (𝒜A · |>.restrictScalars R) where
  __ := MvPolynomial.mapAlgHom (Algebra.ofId R A)
  map_mem hp := (coeffGradedHom R n (algebraMap R A)).map_mem hp

private def coefficientTensorGradedHom : 𝒯 →ₐᵍ[A] 𝒜A :=
  GradedAlgHom.liftEquiv _ _ (coefficientGradedHom R A n)

private theorem coefficientTensorGradedHom_eq :
    (coefficientTensorGradedHom R A n).toAlgHom =
      (MvPolynomial.algebraTensorAlgEquiv R A (σ := Fin (n + 1))).toAlgHom := by
  refine Algebra.TensorProduct.ext' fun a p => ?_
  change a • MvPolynomial.map (algebraMap R A) p =
    MvPolynomial.algebraTensorAlgEquiv R A (a ⊗ₜ[R] p)
  exact (MvPolynomial.algebraTensorAlgEquiv_tmul R A a p).symm

private def coefficientTensorGradedInv : 𝒜A →+*ᵍ 𝒯 where
  __ := (MvPolynomial.algebraTensorAlgEquiv R A).symm.toRingHom
  map_mem h := Stacks.GradedTransport.symm_mem 𝒯 𝒜A
    (MvPolynomial.algebraTensorAlgEquiv R A).toRingEquiv
    (fun i x hx => by
      change MvPolynomial.algebraTensorAlgEquiv R A x ∈ 𝒜A i
      have hEq : coefficientTensorGradedHom R A n x = MvPolynomial.algebraTensorAlgEquiv R A x :=
        DFunLike.congr_fun (coefficientTensorGradedHom_eq R A n) x
      exact hEq ▸ (coefficientTensorGradedHom R A n).map_mem hx) h

/-- Projective space commutes with extension of the coefficient ring. -/
theorem _root_.AlgebraicGeometry.ProjSpace.isPullback_map :
    IsPullback (map R A n) (π A n) (π R n)
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  let e := (coefficientTensorGradedHom R A n).toGradedRingHom
  let e' := coefficientTensorGradedInv R A n
  have he_apply (x : A ⊗[R] MvPolynomial (Fin (n + 1)) R) :
      e x = MvPolynomial.algebraTensorAlgEquiv R A x :=
    DFunLike.congr_fun (coefficientTensorGradedHom_eq R A n) x
  have h₁ : e'.comp e = GradedRingHom.id 𝒯 := GradedRingHom.ext fun x => by
    change (MvPolynomial.algebraTensorAlgEquiv R A).symm (e x) = x
    rw [he_apply, AlgEquiv.symm_apply_apply]
  have h₂ : e.comp e' = GradedRingHom.id 𝒜A := GradedRingHom.ext fun x => by
    change e ((MvPolynomial.algebraTensorAlgEquiv R A).symm x) = x
    rw [he_apply, AlgEquiv.apply_symm_apply]
  have he := Stacks.GradedRegrading.irrelevant_le_map_of_comp_eq_id h₂
  have he' := Stacks.GradedRegrading.irrelevant_le_map_of_comp_eq_id h₁
  have hmap : coeffGradedHom R n (algebraMap R A) =
    e.comp (Stacks.ProjBaseChange.includeRight 𝒜R A) :=
    GradedRingHom.ext fun x => by
      change _ = e ((1 : A) ⊗ₜ[R] x)
      rw [he_apply, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
      rfl
  have hπ : Proj.map e he ≫ Proj.toSpecZero 𝒯 ≫
      Spec.map (CommRingCat.ofHom (algebraMap A ↥(𝒯 0))) = π A n := by
    rw [Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, π]
    have h0 : e.gradedZeroRingHom.comp (algebraMap A ↥(𝒯 0)) =
        (grad0Equiv A n).toRingHom := by
      refine RingHom.ext fun a => Subtype.ext ?_
      change (coefficientTensorGradedHom R A n).toAlgHom (algebraMap A _ a) =
        algebraMap A (MvPolynomial (Fin (n + 1)) A) a
      exact (coefficientTensorGradedHom R A n).toAlgHom.commutes a
    rw [h0]
  have hπR : Proj.toSpecZero 𝒜R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R ↥(𝒜R 0))) = π R n := rfl
  unfold ProjSpace.map
  simpa only [hπ, hπR] using Stacks.ProjBaseChange.isPullback_map_of_baseChange 𝒜R A
    (irrelevant_le_map_coeffGradedHom R n (algebraMap R A)) he he' h₁ h₂ hmap

end AlgebraicGeometry.ProjSpace
end AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map
