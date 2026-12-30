/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGraphGenerator
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec

/-! # Dividing the constant parameter by its first-order deformation -/

public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
  (V : C.TwoAffineOpenCover)

local notation "A" => V.cover c
local notation "B" => deformationCharts K V c
local notation "D" => deformationCharts (DualNumber K) V c
local notation "s" => HomOver.baseChange V c K
local notation "i" => HomOver.baseChange V c (DualNumber K)

private theorem eps_ratio {R : Type u} [CommRing R] (d z t a : R)
    (hd : d * d = 0) (hz : z * t = a) :
    (1 + d * z) * (t - d * a) = t := by
  rw [add_mul, one_mul, mul_sub, mul_mul_mul_comm d z d a, hd, zero_mul, sub_zero,
    mul_assoc d z t, hz, sub_add_cancel]

private theorem constant_on_overlap (z : (A).A01) :
    (dualNumberThickening K V c).map01 ((s).map01 z) = (i).map01 z := by
  let f := dualNumberThickening K V c
  have he : (s).hom.appLE _ _ (s).inf_le ≫ f.hom.appLE _ _ f.inf_le =
      (i).hom.appLE _ _ (i).inf_le := by
    refine (f.hom.appLE_comp_appLE (s).hom _ _ _ _ _).trans ?_
    exact HomOver.same_app (stage_fst V c (IsScalarTower.toAlgHom K K (DualNumber K))) _ _
  exact ConcreteCategory.congr_hom he z

private theorem first_order_restriction (t : (A).A1) (w : K) :
    (D).ρ1 (graphGenerator (c := c) (U := V.U1) t w) =
      (i).map01 ((A).ρ1 t) - algebraMap (DualNumber K) (D).A01 DualNumber.eps *
        (i).map01 (algebraMap K (A).A01 w) := by
  let r : (A).A1 → (D).A1 :=
    fun a => ((pullback.fst c (specMap K (DualNumber K))).app V.U1).hom a
  have h (a : (A).A1) : (i).map1 a = r a := by
    rw [HomOver.map1_apply]
    change ((pullback.fst c (specMap K (DualNumber K))).appLE V.U1 _ le_rfl).hom a = _
    unfold r
    rw [Scheme.Hom.appLE_eq_app]
  change (D).ρ1 (r t - algebraMap (DualNumber K) (D).A1 DualNumber.eps *
    r (algebraMap K (A).A1 w)) = _
  rw [← h t, ← h (algebraMap K (A).A1 w)]
  rw [map_sub, map_mul, AlgHom.commutes, ← HomOver.map01_ρ1, ← HomOver.map01_ρ1,
    AlgHom.commutes]

/-- On the overlap, z = w/t reads the first-order term of t/(t−εw). -/
theorem graph_generator_ratio (t : (A).A1) (z : (A).A01) (w : K)
    (hz : z * (A).ρ1 t = algebraMap K (A).A01 w) :
    (D).ρ1 (graphGenerator (c := c) (U := V.U1) t 0) =
      oneAddEpsMul K V c ((s).map01 z) *
        (D).ρ1 (graphGenerator (c := c) (U := V.U1) t w) := by
  rw [first_order_restriction, first_order_restriction, map_zero, map_zero, mul_zero, sub_zero,
    oneAddEpsMul, constant_on_overlap]
  symm
  apply eps_ratio
  · rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  · rw [← hz]
    exact (map_mul ((i).hom.appLE _ _ (i).inf_le).hom z ((A).ρ1 t)).symm

end AlgebraicGeometry.RelPicard
