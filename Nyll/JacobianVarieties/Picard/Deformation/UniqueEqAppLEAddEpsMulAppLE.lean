/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Tactic.Abel
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.JacobianVarieties.Picard.BaseChange.AlgEquivSectionsStageBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Unique expansion of sections over the dual numbers -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

section

variable {A B E : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [CommRing E] [Algebra (DualNumber A) E]

/-- Forget the multiplication on dual numbers before distributing the tensor product. -/
def dualPair (A : Type u) [CommRing A] : DualNumber A ≃ₗ[A] A × A where
  toFun x := (x.fst, x.snd)
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Constant and infinitesimal coordinates after tensoring with the dual numbers. -/
noncomputable def dualTensorCoordinates (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    DualNumber A ⊗[A] B ≃ₗ[A] B × B :=
  TensorProduct.congr (dualPair A) (LinearEquiv.refl A B) ≪≫ₗ
    TensorProduct.prodLeft A A A A B ≪≫ₗ
    (TensorProduct.lid A B).prodCongr (TensorProduct.lid A B)

theorem dualTensorCoordinates_tmul (a : DualNumber A) (b : B) :
    dualTensorCoordinates A B (a ⊗ₜ[A] b) = (a.fst • b, a.snd • b) := by
  simp only [dualTensorCoordinates, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]
  change ((TensorProduct.lid A B).prodCongr (TensorProduct.lid A B))
    (TensorProduct.prodLeft A A A A B ((a.fst, a.snd) ⊗ₜ[A] b)) = _
  rw [TensorProduct.prodLeft_tmul]
  rfl

theorem dualChart_bijective (e : DualNumber A ⊗[A] B ≃ₐ[DualNumber A] E)
    (i : B → E) (hi : ∀ x, e ((1 : DualNumber A) ⊗ₜ[A] x) = i x) :
    Function.Bijective (fun p : B × B => i p.1 + algebraMap (DualNumber A) E DualNumber.eps *
      i p.2) := by
  let q := dualTensorCoordinates A B
  have eq : (fun p : B × B => i p.1 + algebraMap (DualNumber A) E DualNumber.eps * i p.2) =
      e ∘ q.symm := by
    funext p
    have expand : q.symm p =
        (1 : DualNumber A) ⊗ₜ[A] p.1 + (DualNumber.eps : DualNumber A) ⊗ₜ[A] p.2 := by
      apply q.injective
      rw [q.apply_symm_apply, map_add]
      simp only [q, dualTensorCoordinates_tmul, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one,
        DualNumber.fst_eps, DualNumber.snd_eps, one_smul, zero_smul, Prod.mk_add_mk,
        add_zero, zero_add]
    have he := AlgEquiv.commutes (R := DualNumber A) (A₁ := DualNumber A ⊗[A] B)
      (A₂ := E) e DualNumber.eps
    rw [Function.comp_apply, expand, map_add, hi, ← hi p.2, ← he, ← map_mul,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  rw [eq]
  exact e.bijective.comp q.symm.bijective

end

theorem existsUnique_eq_appLE_add_eps_mul_appLE_of_isAffineOpen
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) (A : Type u) [CommRing A]
      [Algebra R A]
    (U : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A)).Opens) (hU : IsAffineOpen U)
    (U' : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R (DualNumber A))).Opens)
    (hU' : RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A
      (DualNumber A))) ⁻¹ᵁ U = U')
    (u : Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R (DualNumber A)), U')) :
    let _ : Algebra (DualNumber A)
        Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R (DualNumber A)), U') :=
      Scheme.TwoAffineOpenCover.algebraOfHom
      (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (DualNumber A))) U'
    ∃! ab : Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), U) ×
        Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), U),
      u = ((RelPicard.baseChangeSnd c
              (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A (DualNumber A)))).appLE U U'
                hU'.ge).hom ab.1
          + algebraMap (DualNumber A) _ DualNumber.eps *
            ((RelPicard.baseChangeSnd c
              (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A (DualNumber A)))).appLE U U'
                hU'.ge).hom ab.2 := by
  intro structureMap
  let : Algebra A Γ(pullback c (Scheme.TwoAffineOpenCover.specMap R A), U) :=
    Scheme.TwoAffineOpenCover.algebraOfHom (pullback.snd c
      (Scheme.TwoAffineOpenCover.specMap R A)) U
  obtain ⟨e, h⟩ := exists_algEquiv_sections_stage_baseChange_of_isAffineOpen c A (DualNumber A)
    U hU U' hU'
  obtain ⟨inj, surj⟩ := dualChart_bijective e _ h
  obtain ⟨coeffs, eq⟩ := surj u
  exact ⟨coeffs, eq.symm, fun _ repr => inj (repr.symm.trans eq.symm)⟩

end AlgebraicGeometry.RelPicard
