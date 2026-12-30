/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.DivisorClassMap
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveRingEquivFunctionField
import Nyll.AlgebraicCurves.Models.Construction.Transport
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor

/-! # Dimensions of sections of a difference of two point divisors -/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace AlgebraicCurve.CurveModel

private theorem productClass {X : Scheme.{u}} {A : Type*} [AddCommGroup A]
    (c : X.IdealSheafData → A)
    (add : ∀ I J : X.IdealSheafData, I.IsInvertible → J.IsInvertible → c (I * J) = c I + c J)
    {ι : Type*} (I : ι → X.IdealSheafData) (h : ∀ i, (I i).IsInvertible) (s : Finset ι) :
    (∏ i ∈ s, I i).IsInvertible ∧ c (∏ i ∈ s, I i) = ∑ i ∈ s, c (I i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    have u : (1 : X.IdealSheafData).IsInvertible := Scheme.IdealSheafData.isInvertible_top
    have eq := add 1 1 u u
    rw [one_mul] at eq
    exact ⟨u, (add_left_cancel ((add_zero _).trans eq)).symm⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, add _ _ (h i) ih.1, ih.2]
    exact ⟨(h i).mul ih.1, rfl⟩

theorem finrank_H0_sectionsOf_invModule_prod_ker_tensor_module_prod_ker_eq_ell
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    {F : Type u} [Field F] [Algebra K F] (M : CurveModel K F) (e : M.C ≅ X) (he : e.hom ≫ x =
      M.toBase)
    {a b : ℕ} (P : Fin a → {p : Spec (CommRingCat.of K) ⟶ X // p ≫ x = 𝟙 _})
    (Q : Fin b → {p : Spec (CommRingCat.of K) ⟶ X // p ≫ x = 𝟙 _}) (𝒱 : X.TwoAffineOpenCover) :
    Module.Finite K (𝒱.sectionsOf x ((∏ m, (P m).val.ker).invModule ⊗ (∏ j,
      (Q j).val.ker).module)).H0 ∧
    Module.Finite K (𝒱.sectionsOf x ((∏ m, (P m).val.ker).invModule ⊗ (∏ j,
      (Q j).val.ker).module)).H1 ∧
    Module.finrank K (𝒱.sectionsOf x
        ((∏ m, (P m).val.ker).invModule ⊗ (∏ j, (Q j).val.ker).module)).H0 =
      ell ((∑ m, Finsupp.single (M.pointEquivPlace ⟨(P m).val ≫ e.inv, by
              rw [Category.assoc, ← he, e.inv_hom_id_assoc]; exact (P m).property⟩) (1 : ℤ)) -
           ∑ j, Finsupp.single (M.pointEquivPlace ⟨(Q j).val ≫ e.inv, by
              rw [Category.assoc, ← he, e.inv_hom_id_assoc]; exact (Q j).property⟩) (1 : ℤ)) := by
  let N := M.transport x e he
  have : IsCurveOver K F :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      x N.ffEquiv N.ffEquiv_algebraMap
  obtain ⟨cl, iso, tensor, unit, point, cohom⟩ := N.exists_divisorClassMap
  let c : X.IdealSheafData → Pic K F := fun I => cl I.invModule
  have add (I J : X.IdealSheafData) (i : I.IsInvertible) (j : J.IsInvertible) :
      c (I * J) = c I + c J :=
    (iso _ _ (i.mul j).isInvertible_invModule (i.nonempty_mul_invModule_iso_tensor j)).trans
      (tensor _ _ i.isInvertible_invModule j.isInvertible_invModule)
  have compute {n : ℕ} (R : Fin n → {p : Spec (.of K) ⟶ X // p ≫ x = 𝟙 _}) :
      (∏ i, (R i).val.ker).IsInvertible ∧
      cl (∏ i, (R i).val.ker).invModule =
        QuotientAddGroup.mk (∑ i, Finsupp.single (N.pointEquivPlace (R i)) (1 : ℤ)) := by
    obtain ⟨h, eq⟩ := productClass c add (fun i => (R i).val.ker)
      (fun i => Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := x) (R i).val (R i).property)
      Finset.univ
    refine ⟨h, eq.trans ?_⟩
    rw [QuotientAddGroup.mk_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simpa only [pow_one, one_smul, c] using! (point (R i) 1).1
  obtain ⟨i, hi⟩ := compute P
  obtain ⟨j, hj⟩ := compute Q
  let B := ∏ r, (Q r).val.ker
  have cancel : cl B.module + cl B.invModule = 0 :=
    (tensor _ _ j.isInvertible_module j.isInvertible_invModule).symm.trans
      ((iso _ _ (j.isInvertible_module.tensor j.isInvertible_invModule)
        j.nonempty_module_tensor_invModule_iso.1).trans unit)
  let D := fun {n : ℕ} (R : Fin n → {p : Spec (.of K) ⟶ X // p ≫ x = 𝟙 _}) =>
    ∑ l, Finsupp.single (N.pointEquivPlace (R l)) (1 : ℤ)
  have classEq : QuotientAddGroup.mk (D P - D Q) =
      cl ((∏ m, (P m).val.ker).invModule ⊗ B.module) := by
    rw [QuotientAddGroup.mk_sub, tensor _ _ i.isInvertible_invModule j.isInvertible_module,
      eq_neg_of_add_eq_zero_left cancel, sub_eq_add_neg]
    exact congrArg₂ (fun z w : Pic K F => z + -w) hi.symm hj.symm
  obtain ⟨h₀, h₁, rank, _⟩ := cohom 𝒱 _ (i.isInvertible_invModule.tensor j.isInvertible_module)
    _ classEq
  refine ⟨h₀, h₁, ?_⟩
  simpa only [D, N, transport_pointEquivPlace] using! rank

end AlgebraicCurve.CurveModel
