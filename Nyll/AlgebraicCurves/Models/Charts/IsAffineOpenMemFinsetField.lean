/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeCurve

/-!
# Affine opens containing a finite set on a proper smooth curve
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurve

theorem exists_isAffineOpen_forall_mem_of_finset_of_field {K : Type u} [Field K]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (F : Finset C) :
    ∃ U : C.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U := by
  let : IsCurve K c :=
    { toIsIntegral := inferInstance
      topologicalKrullDim_eq_one := topologicalKrullDim_eq_of_smoothOfRelativeDimension c 1 }
  have h := hasAffineFinitePointsInFibres_of_isCurve K c
  exact h (IsLocalRing.closedPoint K) (F : Set C) F.finite_toSet
    (fun x _ => Subsingleton.elim (c.base x) (IsLocalRing.closedPoint K))

end AlgebraicCurve
