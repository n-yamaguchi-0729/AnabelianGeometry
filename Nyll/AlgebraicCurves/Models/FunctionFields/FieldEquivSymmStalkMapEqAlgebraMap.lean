/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteAlongIsIntegral
import Nyll.AlgebraicCurves.Models.Points.HomPointPlaceRestrictEq
import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq
import Nyll.SchemeTheory.Morphisms.SectionRigidity
import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality

/-! # Recovering a field embedding from its action on closed points -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicCurve.CurveModel

theorem ffEquiv_symm_stalkMap_eq_algebraMap
    {k : Type u} [Field k] [IsAlgClosed k] {F F' : Type v} [Field F] [Field F'] [Algebra k F]
      [Algebra k F']
    [IsCurveOver k F] [IsCurveOver k F'] [Algebra.EssFiniteType k F] [Algebra.EssFiniteType k F']
    [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
    (M : CurveModel k F) (M' : CurveModel k F')
    (π : M'.C ⟶ M.C) (hπ : π ≫ M.toBase = M'.toBase)
    [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (hplace : ∀ (y : {q : Spec (CommRingCat.of k) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _})
        (x : {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
      y.val ≫ π = x.val → (M'.pointEquivPlace y).restrict F = M.pointEquivPlace x)
    (p : M'.C) (s : M.C.presheaf.stalk (π.base p)) :
    M'.ffEquiv.symm (algebraMap _ M'.C.functionField (π.stalkMap p s)) =
      algebraMap F F' (M.ffEquiv.symm (algebraMap _ M.C.functionField s)) := by
  let ι := IsScalarTower.toAlgHom k F F'
  have integral : ι.toRingHom.IsIntegral := fun z => Algebra.IsIntegral.isIntegral (R := F) z
  obtain ⟨g, over, _, _, _, _, square, image, _⟩ :=
    exists_finite_flat_hom_of_algHom M M' ι integral (finiteAlong_of_isIntegral ι integral)
  have eq : π = g := by
    apply ext_of_forall_comp_eq_of_isAlgClosed M'.toBase M.toBase hπ over
    intro q hq
    let y := (⟨q, hq⟩ : {p : Spec (.of k) ⟶ M'.C // p ≫ M'.toBase = 𝟙 _})
    let x := (⟨q ≫ π, by rw [Category.assoc, hπ, hq]⟩ :
      {p : Spec (.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _})
    let z := (⟨q ≫ g, by rw [Category.assoc, over, hq]⟩ :
      {p : Spec (.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _})
    have hxz : x = z := M.pointEquivPlace.injective ((hplace y x rfl).symm.trans
      (pointRestriction M M' ι integral g image y z rfl))
    exact congrArg Subtype.val hxz
  subst g
  obtain ⟨dense, field⟩ := canonicalOfSquare π _ square
  rw [← π.functionFieldMap_algebraMap_stalk dense p s, field]
  exact M'.ffEquiv.symm_apply_apply _

end AlgebraicCurve.CurveModel
