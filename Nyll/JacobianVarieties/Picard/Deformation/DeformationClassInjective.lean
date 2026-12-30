/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Tactic.LinearCombination
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.JacobianVarieties.Picard.Deformation.RigKerDualNumberIsFrameOnMapEqOneAddEpsMulSmul
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassMapMul

/-! Injectivity of the deformation class. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (isFrameOn_unit_smul)

/-- A change of local generators with the prescribed ratio gives an isomorphism. -/
private theorem iso_of_ratio {X : Scheme.{u}} (V : X.TwoAffineOpenCover) {L N : X.Modules}
    {a : Γ(L, V.U0)} {b : Γ(L, V.U1)} {d : Γ(N, V.U0)} {e : Γ(N, V.U1)}
    (ha : Scheme.Modules.IsFrameOn a V.U0) (hb : Scheme.Modules.IsFrameOn b V.U1)
    (hd : Scheme.Modules.IsFrameOn d V.U0) (he : Scheme.Modules.IsFrameOn e V.U1)
    (r s t : Γ(X, V.U0 ⊓ V.U1)) (inv : s * r = 1)
    (left : L.presheaf.map (homOfLE inf_le_right).op b =
      r • L.presheaf.map (homOfLE inf_le_left).op a)
    (right : N.presheaf.map (homOfLE inf_le_right).op e =
      t • N.presheaf.map (homOfLE inf_le_left).op d)
    (u : Γ(X, V.U0)) (v : Γ(X, V.U1)) (hu : IsUnit u) (hv : IsUnit v)
    (ratio : X.presheaf.map (homOfLE (inf_le_right : V.U0 ⊓ V.U1 ≤ V.U1)).op v * t =
      r * X.presheaf.map (homOfLE (inf_le_left : V.U0 ⊓ V.U1 ≤ V.U0)).op u) :
    Nonempty (L ≅ N) := by
  refine Scheme.Modules.IsFrameOn.nonempty_iso_of_map_eq_smul_of_map_eq_smul V.sup_eq_top ha hb
    (isFrameOn_unit_smul hd u hu) (isFrameOn_unit_smul he v hv) s ?_ ?_
  · rw [left, smul_smul, inv, one_smul]
  · erw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, right, smul_smul _ t, ratio,
      smul_smul, ← mul_assoc, inv, one_mul]

private theorem infinitesimal_unit {A E : Type u} [CommRing A] [CommRing E]
    [Algebra (DualNumber A) E] (a : E) :
    IsUnit (1 + algebraMap (DualNumber A) E DualNumber.eps * a) := by
  let z := algebraMap (DualNumber A) E DualNumber.eps
  have nil : IsNilpotent (z * a) := by
    refine ⟨2, ?_⟩
    rw [pow_two, mul_mul_mul_comm, show z * z = 0 from
      (map_mul (algebraMap (DualNumber A) E) DualNumber.eps DualNumber.eps).symm.trans
        (by rw [DualNumber.eps_mul_eps, map_zero]), zero_mul]
  exact nil.isUnit_one_add

/-- Every representative, including a prescribed one, comes from actual frames. -/
theorem IsDeformationClassMap.frames_for_representative
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 _) c}
    {A : Type u} [CommRing A] [Algebra R A] {𝒱 : C.TwoAffineOpenCover}
    {δ : RigKerDualNumber c ε A → H1StructureSheaf c A 𝒱} (hδ : IsDeformationClassMap c ε A 𝒱 δ)
    (M : RigKerDualNumber.Carrier c ε A) (r : (deformationCharts A 𝒱 c).A01)
    (hr : δ (Quotient.mk _ M) = Submodule.Quotient.mk r) :
    ∃ (a : Γ(M.val.L, (𝒱.pullback c (DualNumber A)).U0))
      (b : Γ(M.val.L, (𝒱.pullback c (DualNumber A)).U1)),
      Scheme.Modules.IsFrameOn a (𝒱.pullback c (DualNumber A)).U0 ∧
      Scheme.Modules.IsFrameOn b (𝒱.pullback c (DualNumber A)).U1 ∧
      transitionEquation c A 𝒱 M.val.L a b r := by
  obtain ⟨a, b, t, ha, hb, glue⟩ :=
    RigKerDualNumber.exists_isFrameOn_and_map_eq_oneAddEpsMul_smul c ε A 𝒱 M
  have h := hr.symm.trans (hδ M a b t ha hb glue)
  obtain ⟨⟨p, q⟩, bound⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.eq _).mp h)
  rw [TwoChartCech.Sections.cechDiff_apply, TwoChartCech.Cover.lineBundle_r0_apply,
    TwoChartCech.Cover.lineBundle_r1_apply, Units.val_one, one_mul] at bound
  let W := deformationCharts (DualNumber A) 𝒱 c
  let i := dualNumberThickening A 𝒱 c
  let u : W.A0 := 1 + algebraMap (DualNumber A) _ DualNumber.eps * i.map0 p
  let v : W.A1 := 1 + algebraMap (DualNumber A) _ DualNumber.eps * i.map1 q
  have ratio : W.ρ1 v * oneAddEpsMul A 𝒱 c t = oneAddEpsMul A 𝒱 c r * W.ρ0 u := by
    have cob : (deformationCharts A 𝒱 c).ρ1 q + t = r + (deformationCharts A 𝒱 c).ρ0 p :=
      sub_eq_sub_iff_add_eq_add.mp bound
    have eq := congrArg (oneAddEpsMul A 𝒱 c) cob
    rw [transition_add, transition_add] at eq
    unfold u v
    erw [map_add, map_one, _root_.map_mul, AlgHom.commutes,
      map_add, map_one, _root_.map_mul,
      AlgHom.commutes, ← i.map01_ρ0, ← i.map01_ρ1]
    exact eq
  refine ⟨_, _, isFrameOn_unit_smul ha u (infinitesimal_unit (A := A) (i.map0 p)),
    isFrameOn_unit_smul hb v (infinitesimal_unit (A := A) (i.map1 q)), ?_⟩
  unfold transitionEquation
  erw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, glue, smul_smul, smul_smul]
  let V := 𝒱.pullback c (DualNumber A)
  exact congrArg (fun z : Γ(pullback c (specMap R (DualNumber A)), V.U0 ⊓ V.U1) =>
    z • M.val.L.presheaf.map (homOfLE inf_le_left).op a) ratio

theorem IsDeformationClassMap.injective
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 (Spec
      (.of R))) c}
    {A : Type u} [CommRing A] [Algebra R A] {𝒱 : C.TwoAffineOpenCover}
    {δ : RigKerDualNumber c ε A → H1StructureSheaf c A 𝒱} (hδ : IsDeformationClassMap c ε A 𝒱 δ) :
    Function.Injective δ := by
  intro x y h
  obtain ⟨M, rfl, a, b, r, ha, hb, m⟩ := exists_normalized_frames 𝒱 x
  obtain ⟨N, rfl⟩ := Quotient.exists_rep y
  obtain ⟨d, e, hd, he, n⟩ :=
    hδ.frames_for_representative N r (h.symm.trans (hδ M a b r ha hb m))
  refine Quotient.sound (iso_of_ratio (𝒱.pullback c (DualNumber A)) ha hb hd he
    (oneAddEpsMul A 𝒱 c r) (oneAddEpsMul A 𝒱 c (-r)) (oneAddEpsMul A 𝒱 c r)
    (transition_inv A 𝒱 c r) m n 1 1 isUnit_one isUnit_one ?_)
  erw [map_one, map_one, one_mul, mul_one]

end AlgebraicGeometry.RelPicard
