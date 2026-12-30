/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring.RingNF
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverStageBaseChangeIsosStructureSheaf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.JacobianVarieties.Picard.Deformation.IsFrameOnMapEqOneAddEpsMulSmul
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassNatural
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassMapMul

/-! Independence of the deformation class from the frames. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover MonoidalCategory
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle

noncomputable section

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (A : Type u) [CommRing A] [Algebra R A] (V : C.TwoAffineOpenCover)

/-- The logarithmic coefficients of the changes of frame give the Čech coboundary. -/
private theorem quotient_eq_of_ratio (u : (deformationCharts (DualNumber A) V c).A0)
    (v : (deformationCharts (DualNumber A) V c).A1) (hu : IsUnit u) (hv : IsUnit v)
    (f g : (deformationCharts A V c).A01)
    (eq : (deformationCharts (DualNumber A) V c).ρ1 v * oneAddEpsMul A V c g =
      oneAddEpsMul A V c f * (deformationCharts (DualNumber A) V c).ρ0 u) :
    (Submodule.Quotient.mk f : H1StructureSheaf c A V) = Submodule.Quotient.mk g := by
  let B := deformationCharts A V c
  let D := deformationCharts (DualNumber A) V c
  let i := dualNumberThickening A V c
  let k := reductionCover c A V
  let r := (k.hom.appLE _ _ k.inf_le).hom
  obtain ⟨h, j, m⟩ := infinitesimal_charts c A V
  obtain ⟨x, hx⟩ := h.factor hu
  obtain ⟨y, hy⟩ := j.factor hv
  have a : D.ρ0 u = constants01 c A V (r (D.ρ0 u)) * oneAddEpsMul A V c (B.ρ0 x) := by
    change D.ρ0 u = i.map01 (k.map01 (D.ρ0 u)) * _
    rw [k.map01_ρ0, i.map01_ρ0, oneAddEpsMul, i.map01_ρ0]
    exact (congrArg D.ρ0 hx).trans (by
      rw [map_mul, map_add, map_one, map_mul, AlgHom.commutes]
      rfl)
  have b : D.ρ1 v = constants01 c A V (r (D.ρ1 v)) * oneAddEpsMul A V c (B.ρ1 y) := by
    change D.ρ1 v = i.map01 (k.map01 (D.ρ1 v)) * _
    rw [k.map01_ρ1, i.map01_ρ1, oneAddEpsMul, i.map01_ρ1]
    exact (congrArg D.ρ1 hy).trans (by
      rw [map_mul, map_add, map_one, map_mul, AlgHom.commutes]
      rfl)
  have red (t : B.A01) : r (oneAddEpsMul A V c t) = 1 := by
    erw [oneAddEpsMul, map_add, map_one, map_mul, m.reduce, zero_mul, add_zero]
  have same := congrArg r eq
  erw [map_mul, map_mul, red, red, mul_one, one_mul] at same
  rw [a, b, same, mul_assoc, mul_left_comm (oneAddEpsMul A V c f), ← transition_add,
    ← transition_add] at eq
  have key : B.ρ1 y + g = f + B.ρ0 x :=
    m.principal_injective ((((hu.map D.ρ0).map r).map (constants01 c A V)).mul_left_cancel eq)
  refine (Submodule.Quotient.eq _).mpr (LinearMap.mem_range.mpr ⟨(x, y), ?_⟩)
  rw [TwoChartCech.Sections.cechDiff_apply, TwoChartCech.Cover.lineBundle_r0_apply,
    TwoChartCech.Cover.lineBundle_r1_apply, Units.val_one, one_mul]
  exact sub_eq_sub_iff_add_eq_add.mpr key

private theorem compare_frames
    (L : (pullback c (specMap R (DualNumber A))).Modules)
    {a a' : Γ(L, (V.pullback c (DualNumber A)).U0)}
    {b b' : Γ(L, (V.pullback c (DualNumber A)).U1)}
    {f g : (deformationCharts A V c).A01}
    (ha : Scheme.Modules.IsFrameOn a (V.pullback c (DualNumber A)).U0)
    (hb : Scheme.Modules.IsFrameOn b (V.pullback c (DualNumber A)).U1)
    (hf : transitionEquation c A V L a b f)
    (ha' : Scheme.Modules.IsFrameOn a' (V.pullback c (DualNumber A)).U0)
    (hb' : Scheme.Modules.IsFrameOn b' (V.pullback c (DualNumber A)).U1)
    (hg : transitionEquation c A V L a' b' g) :
    (Submodule.Quotient.mk f : H1StructureSheaf c A V) = Submodule.Quotient.mk g := by
  obtain ⟨u, hu, h⟩ := ha'.exists_isUnit_smul_eq ha le_rfl le_rfl
  obtain ⟨v, hv, k⟩ := hb'.exists_isUnit_smul_eq hb le_rfl le_rfl
  simp only [map_le_refl] at h k
  unfold transitionEquation at hf hg
  rw [← h, ← k, Scheme.Modules.map_smul, Scheme.Modules.map_smul, hg,
    smul_smul, smul_smul] at hf
  exact quotient_eq_of_ratio c A V u v hu hv f g ((ha' inf_le_left inf_le_left).1 hf)

/-- Select normalized frames on representatives. Their values in cohomology are
independent of both the frames and the representative. -/
theorem exists_isDeformationClassMap (ε : SchemeHomOver (𝟙 _) c)
    (A : Type u) [CommRing A] [Algebra R A] (𝒱 : C.TwoAffineOpenCover) :
    ∃ δ : RigKerDualNumber c ε A → H1StructureSheaf c A 𝒱, IsDeformationClassMap c ε A 𝒱 δ := by
  choose N rep a b t ha hb eq using
    (fun x : RigKerDualNumber c ε A => exists_normalized_frames 𝒱 x)
  refine ⟨fun x => Submodule.Quotient.mk (t x), ?_⟩
  intro M u v f hu hv glue
  let x : RigKerDualNumber c ε A := Quotient.mk _ M
  obtain ⟨i⟩ := (Quotient.exact (rep x) : Nonempty ((N x).val.L ≅ M.val.L))
  exact compare_frames c A 𝒱 M.val.L ((ha x).map_iso i) ((hb x).map_iso i)
    (map_overlap_equation i.hom (eq x)) hu hv glue

end

end AlgebraicGeometry.RelPicard
