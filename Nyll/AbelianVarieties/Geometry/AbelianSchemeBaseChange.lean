/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Geometrically.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Nyll.SchemeTheory.Fibers.SchemeFibreEndo
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral

import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Grp
import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj

/-! # Base change of abelian schemes -/

@[expose] public section

namespace GoodReductionJacobian

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- A pullback of an abelian scheme carries the transported group law and the abelian scheme
properties over its new base. -/
theorem AbelianSchemePropertyBundle.of_isPullback
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f)
    {R' : Type u} [CommRing R'] {ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)}
    {A' : Scheme.{u}} {f' : A' ⟶ Spec (CommRingCat.of R')} {g : A' ⟶ A}
    (hg : IsPullback g f' f ι) :
    AbelianSchemePropertyBundle R' f' where
  smooth := MorphismProperty.of_isPullback hg hA.smooth
  proper := MorphismProperty.of_isPullback hg hA.proper
  connectedFibres := by
    have : GeometricallyConnected f' :=
      MorphismProperty.of_isPullback (P := @GeometricallyConnected) hg
        hA.geometricallyConnected_of_commRing
    exact f'.isConnected_preimage_singleton
  hasGroupLaw := hA.hasGroupLaw.map fun law =>
    let sourceGroup : GrpObj (Over.mk f) := law.grpObjOverMk
    let pullbackGroup := (Over.pullback ι).mapGrp.obj (Grp.mk (Over.mk f))
    let : GrpObj (Over.mk (pullback.snd f ι)) := pullbackGroup.grp
    let comparison : Over.mk f' ≅ Over.mk (pullback.snd f ι) :=
      Over.isoMk hg.isoPullback hg.isoPullback_hom_snd
    let : GrpObj (Over.mk f') := GrpObj.ofIso comparison.symm
    relativeGroupLawOfGrpObj R' f'

/-- Base change of an abelian scheme to a field carries the pulled-back group law. -/
theorem AbelianSchemePropertyBundle.baseChange_of_field
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) {k : Type u} [Field k]
    (ι : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
    AbelianSchemePropertyBundle k (pullback.snd f ι) :=
  hA.of_isPullback (IsPullback.of_hasPullback f ι)

end GoodReductionJacobian

attribute [-simp]
  GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase
  GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe
  GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe
  GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase
  GoodReductionJacobian.RelativeGroupLaw.baseChange_inv
  GoodReductionJacobian.RelativeGroupLaw.baseChange_mul
  GoodReductionJacobian.RelativeGroupLaw.baseChange_one

attribute [-simp]
  GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase
  GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe
  GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe
  GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase
  GoodReductionJacobian.RelativeGroupLaw.fibre_inv
  GoodReductionJacobian.RelativeGroupLaw.fibre_mul
  GoodReductionJacobian.RelativeGroupLaw.fibre_one

attribute [-simp]
  GoodReductionJacobian.RelativeGroupLaw.nsmul_zero
  GoodReductionJacobian.RelativeGroupLaw.nsmul_succ
  GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset

attribute [-simp]
  NeronModelInfra.schemeHomOverComp_id_left
  NeronModelInfra.schemeHomOverComp_id_right
  NeronModelInfra.schemeHomOverId_coe
  NeronModelInfra.schemeHomOverComp_coe
  NeronModelInfra.fibreRestrictAlong_coe_comp_fst
  NeronModelInfra.fibreRestrictAlong_coe_comp_snd
  AlgebraicGeometry.schemeFibreEndo_fst
  AlgebraicGeometry.schemeFibreEndo_snd
