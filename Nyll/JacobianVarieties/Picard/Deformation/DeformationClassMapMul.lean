/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Tactic.LinearCombination
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.JacobianVarieties.Picard.Deformation.RigKerDualNumberIsFrameOnMapEqOneAddEpsMulSmul
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality

/-! Multiplication and addition of deformation classes. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover MonoidalCategory

/-- Any class can be evaluated using its normalized frames. -/
theorem exists_normalized_frames
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 _) c} {A : Type u} [CommRing A] [Algebra R A]
    (V : C.TwoAffineOpenCover) (x : RigKerDualNumber c ε A) :
    ∃ (M : RigKerDualNumber.Carrier c ε A), Quotient.mk _ M = x ∧
      ∃ (a : Γ(M.val.L, (V.pullback c (DualNumber A)).U0))
        (b : Γ(M.val.L, (V.pullback c (DualNumber A)).U1)) (t : (deformationCharts A V c).A01),
        Scheme.Modules.IsFrameOn a (V.pullback c (DualNumber A)).U0 ∧
        Scheme.Modules.IsFrameOn b (V.pullback c (DualNumber A)).U1 ∧
        transitionEquation c A V M.val.L a b t := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep x
  exact ⟨M, rfl, RigKerDualNumber.exists_isFrameOn_and_map_eq_oneAddEpsMul_smul c ε A V M⟩

theorem IsDeformationClassMap.map_mul
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 (Spec
      (.of R))) c}
    {A : Type u} [CommRing A] [Algebra R A] {𝒱 : C.TwoAffineOpenCover}
    {δ : RigKerDualNumber c ε A → H1StructureSheaf c A 𝒱} (hδ : IsDeformationClassMap c ε A 𝒱 δ)
    (x y : RigKerDualNumber c ε A) :
    δ (RigKerDualNumber.mul c ε A x y) = δ x + δ y := by
  obtain ⟨M, rfl, a, b, u, ha, hb, glue⟩ := exists_normalized_frames 𝒱 x
  obtain ⟨N, rfl, d, e, v, hd, he, seam⟩ := exists_normalized_frames 𝒱 y
  rw [hδ M a b u ha hb glue, hδ N d e v hd he seam, ← Submodule.Quotient.mk_add]
  apply hδ ⟨M.val.tensor N.val, RigKerDualNumber.tensor_mem c ε A M N⟩
    _ _ (u + v) (ha.tensorSections hd) (hb.tensorSections he)
  unfold transitionEquation at glue seam ⊢
  change (M.val.L ⊗ N.val.L).presheaf.map _ (Scheme.Modules.tensorSections b e) =
    _ • (M.val.L ⊗ N.val.L).presheaf.map _ (Scheme.Modules.tensorSections a d)
  rw [Scheme.Modules.map_homOfLE_tensorSections, Scheme.Modules.map_homOfLE_tensorSections,
    glue, seam, Scheme.Modules.tensorSections_smul_pair]
  exact congrArg (fun z : (deformationCharts (DualNumber A) 𝒱 c).A01 =>
    (show Γ(pullback c (specMap R (DualNumber A)),
      (𝒱.pullback c (DualNumber A)).U0 ⊓ (𝒱.pullback c (DualNumber A)).U1) from z) •
    Scheme.Modules.tensorSections (M.val.L.presheaf.map (homOfLE inf_le_left).op a)
      (N.val.L.presheaf.map (homOfLE inf_le_left).op d)) (transition_add A 𝒱 c u v).symm

end AlgebraicGeometry.RelPicard
