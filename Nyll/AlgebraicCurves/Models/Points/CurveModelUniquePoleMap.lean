/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.HomAlgHom
public import Nyll.AlgebraicCurves.Places.Evaluation.PlaceValueRestrictAlong

/-! # Specializing a curve morphism at the unique pole of a target function -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicCurve.CurveModel

universe u

variable {K F F' : Type u} [Field K] [CharZero K] [Field F] [Field F']
  [Algebra K F] [Algebra K F']

/-- If the pullback of a function has a pole at a closed point and the
function has only one pole on the target, the morphism carries the closed
point to that pole. -/
theorem eq_uniquePole_of_ord_pullback_neg (M : CurveModel K F) (N : CurveModel K F')
    (f : F →ₐ[K] F') (hfin : finrankAlong K f ≠ 0)
    (π : N.C ⟶ M.C)
    (hGeneric : N.C.fromSpecStalk (genericPoint N.C) ≫ π =
      Spec.map (CommRingCat.ofHom
        (N.ffEquiv.toRingHom.comp (f.toRingHom.comp M.ffEquiv.symm.toRingHom))) ≫
        M.C.fromSpecStalk (genericPoint M.C))
    (p : closedPoints N.C) (q : closedPoints M.C) (x : F)
    (hp : (N.placeOfPoint p).ord (f x) < 0)
    (hq : ∀ r : closedPoints M.C, (M.placeOfPoint r).ord x < 0 → r = q) :
    π p.val = q.val := by
  let : Algebra F F' := algebraAlong f
  let : Module.Finite F F' := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  have hInt : f.toRingHom.IsIntegral := fun y => IsIntegral.of_finite F y
  obtain ⟨π', _, _, _, _, _, hGen', hPoint', hUnique⟩ :=
    M.exists_hom_of_algHom N f hInt (inferInstanceAs (Module.Finite F F'))
  have hπ : π = π' := hUnique π (hGeneric.trans hGen'.symm)
  obtain ⟨hr, hPlace⟩ := hPoint' p
  have hOrd : (M.placeOfPoint ⟨π' p.val, hr⟩).ord x < 0 := by
    rw [hPlace]
    exact (Place.ord_restrictAlong_neg_iff f hInt (N.placeOfPoint p) x).mpr hp
  exact (congrArg (fun a : N.C ⟶ M.C => a p.val) hπ).trans
    (congrArg Subtype.val (hq ⟨π' p.val, hr⟩ hOrd))

end AlgebraicCurve.CurveModel
