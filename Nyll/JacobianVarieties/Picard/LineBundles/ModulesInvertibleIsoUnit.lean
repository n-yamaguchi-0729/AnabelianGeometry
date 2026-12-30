/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import StacksFrontier.Algebra.TrivSqZeroExtKernel
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleIsoUnitPullbackSquareZero
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! Triviality of invertible modules. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

/-- For a split square-zero reduction the quotient map factors through the reduction
via the given section. This gives the test for triviality on the quotient spectrum. -/
theorem trivial_of_split_squareZero {D B : Type u} [CommRing D] [CommRing B]
    (r : D →+* B) (i : B →+* D) (left : Function.LeftInverse r i)
    (sq : RingHom.ker r ^ 2 = ⊥) (M : (Spec (.of D)).Modules)
    (line : Scheme.Modules.IsInvertible M)
    (h : Nonempty ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom r))).obj M ≅
      SheafOfModules.unit (Spec (.of B)).ringCatSheaf)) :
    Nonempty (M ≅ SheafOfModules.unit (Spec (.of D)).ringCatSheaf) := by
  let q := Ideal.Quotient.mk (RingHom.ker r)
  let s := Spec.map (CommRingCat.ofHom (q.comp i))
  have factor : s ≫ Spec.map (CommRingCat.ofHom r) = Spec.map (CommRingCat.ofHom q) := by
    have key : (q.comp i).comp r = q := by
      refine RingHom.ext fun x => Ideal.Quotient.eq.mpr ?_
      change r (i (r x) - x) = 0
      rw [map_sub, left, sub_self]
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) key)
  apply Scheme.Modules.IsInvertible.nonempty_iso_unit_of_pullback_squareZero _ sq M line
  exact h.map fun e => Scheme.Modules.pullbackAlongFactorizationIso _ s _ factor M ≪≫
    (Scheme.Modules.pullback s).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso s

theorem Scheme.Modules.IsInvertible.nonempty_iso_unit_of_dualNumber_of_reduction
    (Cr : Type u) [CommRing Cr] (M : (Spec (.of (DualNumber Cr))).Modules)
    (hM : Scheme.Modules.IsInvertible M)
    (h0 : Nonempty ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom Cr Cr Cr).toRingHom))).obj M ≅
        SheafOfModules.unit.{u} (Spec (.of Cr)).ringCatSheaf)) :
    Nonempty (M ≅ SheafOfModules.unit.{u} (Spec (.of (DualNumber Cr))).ringCatSheaf) :=
  trivial_of_split_squareZero (TrivSqZeroExt.fstHom Cr Cr Cr).toRingHom
    (TrivSqZeroExt.inlAlgHom Cr Cr Cr).toRingHom (fun _ => rfl)
    ((pow_two _).trans (TrivSqZeroExt.ker_fstHom_mul_self_eq_bot (R := Cr) (M := Cr))) M hM h0

end AlgebraicGeometry.RelPicard
