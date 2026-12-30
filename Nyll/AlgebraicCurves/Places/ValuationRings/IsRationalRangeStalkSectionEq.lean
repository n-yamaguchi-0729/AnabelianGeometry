/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq

/-!
# Place is Rational of range stalk section eq
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_isRational_of_range_stalk_section_eq

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Opposite

namespace RatPlaceAux

theorem residue_germ_surjective (k : Type u) [Field k] :
    Function.Surjective (fun t : Γ(Spec (CommRingCat.of k), ⊤) =>
      (Spec (CommRingCat.of k)).residue (closedPoint k)
        ((Spec (CommRingCat.of k)).presheaf.germ ⊤ (closedPoint k) trivial t)) := by
  let R := CommRingCat.of k
  have onto : Function.Surjective ((Spec R).presheaf.germ ⊤ (closedPoint k) trivial) := by
    rw [← ΓSpecIso_hom_stalkClosedPointIso_inv]
    exact ((Scheme.ΓSpecIso R) ≪≫ (stalkClosedPointIso R).symm).commRingCatIsoToRingEquiv.surjective
  exact ((Spec R).residue_surjective (closedPoint k)).comp onto

/-- A retraction to the constants supplies a representative for every residue. -/
private theorem rational_of_split {k F : Type*} [Field k] [Field F] [Algebra k F]
    (v : AlgebraicCurve.Place k F) (r : v.toValuationSubring →+* k)
    (hr : ∀ a, r (algebraMap k v.toValuationSubring a) = a) : v.IsRational := by
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨r y, ?_⟩
  change Ideal.Quotient.mk _ (algebraMap k v.toValuationSubring (r y)) =
    Ideal.Quotient.mk _ y
  rw [Ideal.Quotient.eq, mem_maximalIdeal, mem_nonunits_iff]
  intro unit
  exact (unit.map r).ne_zero (by rw [map_sub, hr, sub_self])

end RatPlaceAux

open RatPlaceAux in
theorem _root_.AlgebraicCurve.Place.isRational_of_range_stalk_section_eq
    {k : Type u} [Field k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
    (σ : Spec (CommRingCat.of k) ⟶ X) (hσ : σ ≫ c = 𝟙 _) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∀ (v : AlgebraicCurve.Place k X.functionField),
      (algebraMap (X.presheaf.stalk (σ.base (IsLocalRing.closedPoint k))) X.functionField).range =
        v.toValuationSubring.toSubring → v.IsRational := by
  intro coeff v hv
  let R := CommRingCat.of k
  let p := closedPoint k
  let x := σ.base p
  let φ := algebraMap (X.presheaf.stalk x) X.functionField
  let e : X.presheaf.stalk x ≃+* v.toValuationSubring :=
    (RingEquiv.ofBijective φ.rangeRestrict
      ⟨fun _ _ h => IsFractionRing.injective (X.presheaf.stalk x) X.functionField
        (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).trans
          (RingEquiv.subringCongr hv)
  let i := (Scheme.ΓSpecIso R).inv ≫ c.appTop ≫ X.presheaf.germ ⊤ x trivial
  let r := σ.stalkMap p ≫ (stalkClosedPointIso R).hom
  have retract : i ≫ r = 𝟙 R := by
    have localEq := σ.germ_stalkMap ⊤ p trivial
    have step : X.presheaf.germ ⊤ x trivial ≫ r = σ.appTop ≫ (Scheme.ΓSpecIso R).hom := by
      unfold r
      rw [← Category.assoc]
      refine (congrArg (· ≫ (stalkClosedPointIso R).hom) localEq).trans ?_
      rw [Category.assoc]
      exact congrArg (σ.appTop ≫ ·) (germ_stalkClosedPointIso_hom R)
    unfold i
    rw [Category.assoc, Category.assoc, step,
      ← Category.assoc c.appTop, ← Scheme.Hom.comp_appTop, hσ, Scheme.Hom.id_appTop,
      Category.id_comp, Iso.inv_hom_id]
  apply rational_of_split v (r.hom.comp e.symm.toRingHom)
  intro a
  have fixed : e (i a) = algebraMap k v.toValuationSubring a :=
    Subtype.ext (AlgebraicCurve.baseToFunctionField_apply_eq_algebraMap_stalk c x a).symm
  change r (e.symm (algebraMap k v.toValuationSubring a)) = a
  rw [← fixed, e.symm_apply_apply]
  exact congrArg (fun f : R ⟶ R => f a) retract

end AlgebraicCurves.Places.Proofs.Place_isRational_of_range_stalk_section_eq
end ProofImplementation
