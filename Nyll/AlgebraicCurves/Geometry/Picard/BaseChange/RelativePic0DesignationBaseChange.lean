/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.BaseChange.Points

/-! # The zero section and points of the extended Picard carrier -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
  NeronModelInfra

namespace GoodReductionJacobian.RelativePic0Designation

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  (D : RelativePic0Designation R c) (R' : Type u) [CommRing R'] [Algebra R R']

/-- Extend the section as a point of the pullback in the slice category. -/
abbrev baseChange : RelativePic0Designation R' (SmoothProperCurve.baseChange R c R') :=
  let z := sectionBaseChange R' (c := D.toBase) ⟨D.zeroSection, D.zeroSection_toBase⟩
  ofSection (SmoothProperCurve.baseChange R D.toBase R') z

theorem baseChange_P : (D.baseChange R').P = pullback D.toBase (specMap R R') := rfl

theorem baseChange_toBase : (D.baseChange R').toBase = pullback.snd D.toBase (specMap R R') := rfl

theorem baseChange_zeroSection :
    (D.baseChange R').zeroSection = pullback.lift (specMap R R' ≫ D.zeroSection) (𝟙 _)
      (by rw [Category.assoc, D.zeroSection_toBase, Category.comp_id, Category.id_comp]) := rfl

theorem baseChange_zeroSection_fst :
    (D.baseChange R').zeroSection ≫ pullback.fst D.toBase (specMap R R') =
      specMap R R' ≫ D.zeroSection :=
  sectionBaseChange_coe_fst R' (c := D.toBase) ⟨D.zeroSection, D.zeroSection_toBase⟩

variable {T : Scheme.{u}} (t : T ⟶ Spec (.of R'))

/-- Lift a point over the original base to the base-changed scheme. -/
def baseChangeLift (a : SchemeHomOver (t ≫ specMap R R') D.toBase) :
    SchemeHomOver t (D.baseChange R').toBase :=
  (RelativeGroupLaw.pullbackPoints (specMap R R') D.toBase t).symm a

theorem baseChangeLift_fst (a : SchemeHomOver (t ≫ specMap R R') D.toBase) :
    (D.baseChangeLift R' t a).val ≫ pullback.fst D.toBase (specMap R R') = a.val :=
  congrArg Subtype.val ((RelativeGroupLaw.pullbackPoints
    (specMap R R') D.toBase t).apply_symm_apply a)

theorem eq_baseChangeLift (z : SchemeHomOver t (D.baseChange R').toBase)
    (a : SchemeHomOver (t ≫ specMap R R') D.toBase)
    (hz : z.val ≫ pullback.fst D.toBase (specMap R R') = a.val) :
    z = D.baseChangeLift R' t a :=
  ((RelativeGroupLaw.pullbackPoints (specMap R R') D.toBase t).eq_symm_apply).mpr (Subtype.ext hz)

end GoodReductionJacobian.RelativePic0Designation
