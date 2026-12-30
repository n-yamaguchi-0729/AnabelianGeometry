/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointSourceRayInertia
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSource
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! # Equality of the model place and the supplied generic-source place -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace

namespace EtaleFundamentalGroups.Inertia

/-- A model's original stalk-place correspondence agrees with the source-place
correspondence when the given generic source is its actual generic morphism. -/
theorem curveModel_placeOfPoint_eq_closedPointSourcePlace
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    (M : CurveModel k F)
    (p : Spec (.of F) ⟶ M.C) [IsDominant p] [IsPreimmersion p]
    (hp : p ≫ M.toBase = Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (hgeneric : Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
      M.C.fromSpecStalk (genericPoint M.C) = p)
    (x : closedPoints M.C) :
    M.placeOfPoint x = closedPointSourcePlace M.toBase p hp x := by
  have hfield : (genericFieldSourceRingEquiv p).toRingHom = M.ffEquiv.symm.toRingHom := by
    have hcat : CommRingCat.ofHom (genericFieldSourceRingEquiv p).toRingHom =
        CommRingCat.ofHom M.ffEquiv.symm.toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono (M.C.fromSpecStalk (genericPoint M.C))).mp
      exact (genericFieldSourceIso_hom_fromSpecStalk p).trans hgeneric.symm
    exact congrArg CommRingCat.Hom.hom hcat
  have hmodel := M.range_stalk_eq x
  have hsource := closedPointSourcePlace_range M.toBase p hp x
  change ((genericFieldSourceRingEquiv p).toRingHom.comp
    (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField)).range = _ at hsource
  rw [hfield] at hsource
  apply Place.ext
  apply ValuationSubring.toSubring_injective
  exact hmodel.symm.trans hsource

end EtaleFundamentalGroups.Inertia
