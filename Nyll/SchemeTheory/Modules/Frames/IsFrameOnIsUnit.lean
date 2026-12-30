/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.Ring
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections

import Nyll.SchemeTheory.Modules.Descent.GlueOfCocycle

/-! # Two local frames with a prescribed transition

A unit on the overlap determines a cocycle on the family of the two
opens. The general cocycle construction works without a covering
hypothesis, so the union need not be the whole scheme.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_exists_isFrameOn_of_isUnit

namespace TwoChartGlue

variable {X : Scheme.{u}} (U V : X.Opens) (t : Γ(X, U ⊓ V))

private def chart : ULift.{u} Bool → X.Opens
  | ⟨false⟩ => U
  | ⟨true⟩ => V

private noncomputable def entry (ht : IsUnit t) :
    ∀ i j, Γ(X, chart U V i ⊓ chart U V j)
  | ⟨false⟩, ⟨false⟩ => 1
  | ⟨false⟩, ⟨true⟩ => t
  | ⟨true⟩, ⟨false⟩ => rO (inf_comm V U).le ht.unit.inv
  | ⟨true⟩, ⟨true⟩ => 1

private noncomputable def transition (ht : IsUnit t) : UnitCocycle (chart U V) where
  u := entry U V t ht
  refl i := by
    obtain ⟨i⟩ := i
    cases i <;> rfl
  cocycle i j k := by
    suffices ∀ (T : X.Opens) (a : T ≤ chart U V i ⊓ chart U V j)
        (b : T ≤ chart U V j ⊓ chart U V k) (d : T ≤ chart U V i ⊓ chart U V k),
        rO a (entry U V t ht i j) * rO b (entry U V t ht j k) = rO d (entry U V t ht i k) from
      this _ inf_le_left (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain ⟨k⟩ := k
    cases i <;> cases j <;> cases k <;> intro T a b d
    · exact (congrArg (· * rO b 1) (map_one (rO a))).trans
        ((one_mul _).trans ((map_one (rO b)).trans (map_one (rO d)).symm))
    · exact (congrArg (· * rO b t) (map_one (rO a))).trans (one_mul _)
    · erw [rO_rO (inf_comm V U).le b, ← map_mul (rO a),
        show t * ht.unit.inv = 1 from ht.unit.val_inv, map_one (rO a), map_one (rO d)]
    · exact (congrArg (rO a t * ·) (map_one (rO b))).trans (mul_one _)
    · exact (congrArg (_ * ·) (map_one (rO b))).trans (mul_one _)
    · erw [rO_rO (inf_comm V U).le a, ← map_mul (rO b),
        show ht.unit.inv * t = 1 from ht.unit.inv_val, map_one (rO b), map_one (rO d)]
    · exact (congrArg (· * _) (map_one (rO a))).trans (one_mul _)
    · exact (congrArg (· * rO b 1) (map_one (rO a))).trans
        ((one_mul _).trans ((map_one (rO b)).trans (map_one (rO d)).symm))

theorem exists_isFrameOn'_of_isUnit (ht : IsUnit t) :
    ∃ (M : X.Modules) (a : Γ(M, U)) (b : Γ(M, V)), Scheme.Modules.IsFrameOn a U ∧
      Scheme.Modules.IsFrameOn b V ∧
      (M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b : Γ(M, U ⊓ V)) =
        t • M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a :=
  by
    let c := transition U V t ht
    let i : ULift.{u} Bool := ⟨false⟩
    let j : ULift.{u} Bool := ⟨true⟩
    exact ⟨glueOfCocycle c, glueFrame c i, glueFrame c j,
      isFrameOn_glueFrame c i, isFrameOn_glueFrame c j, map_glueFrame_eq_smul c i j⟩

end TwoChartGlue

theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_isFrameOn_of_isUnit
    {X : Scheme.{u}} (U V : X.Opens) (t : Γ(X, U ⊓ V)) (ht : IsUnit t) :
    ∃ (M : X.Modules) (a : Γ(M, U)) (b : Γ(M, V)),
      Scheme.Modules.IsFrameOn a U ∧ Scheme.Modules.IsFrameOn b V ∧
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b =
        t • M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a :=
  TwoChartGlue.exists_isFrameOn'_of_isUnit U V t ht
end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_exists_isFrameOn_of_isUnit
