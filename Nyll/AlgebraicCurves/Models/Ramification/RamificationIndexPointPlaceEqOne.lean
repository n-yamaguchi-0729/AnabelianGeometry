/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.Unramified.LocalRing
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Ramification.LocalUnramifiedRamification

import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq
import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality

/-! # Unramified neighbourhoods and the index of a point -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v w

namespace AlgebraicCurve

theorem CurveModel.ramificationIndexAlong_pointEquivPlace_eq_one_of_formallyUnramified
    {K : Type u} [Field K] [IsAlgClosed K]
    {L : Type v} [Field L] [Algebra K L] {L' : Type w} [Field L'] [Algebra K L']
    (M : CurveModel K L) (M' : CurveModel K L')
    (φ : L' →ₐ[K] L) (hφ : φ.toRingHom.IsIntegral)
    (πM : M.C ⟶ M'.C) (hπM : πM ≫ M'.toBase = M.toBase)
    (hgen : M.C.fromSpecStalk (genericPoint M.C) ≫ πM =
      Spec.map (CommRingCat.ofHom (M.ffEquiv.toRingHom.comp (φ.toRingHom.comp
        M'.ffEquiv.symm.toRingHom))) ≫
        M'.C.fromSpecStalk (genericPoint M'.C))
    (y : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (V : M.C.Opens) (hyV : y.val.base (IsLocalRing.closedPoint K) ∈ V)
    (hV : FormallyUnramified (V.ι ≫ πM)) :
    Place.ramificationIndexAlong φ (M.pointEquivPlace y) = 1 := by
  let x := pointEquivClosedPoint M.toBase y
  let z : V.toScheme := ⟨x.val, hyV⟩
  let f := V.ι ≫ πM
  have : IsProper (πM ≫ M'.toBase) := by rw [hπM]; infer_instance
  have : IsProper πM := IsProper.of_comp πM M'.toBase
  have hx : πM x.val ∈ closedPoints M'.C := by
    apply mem_closedPoints_iff.mpr
    simpa only [Set.image_singleton] using πM.isClosedMap {x.val} x.property
  let q : closedPoints M'.C := ⟨πM x.val, hx⟩
  let A := M'.C.presheaf.stalk q.val
  let B := V.toScheme.presheaf.stalk z
  let e := (asIso (V.ι.stalkMap z)).commRingCatIsoToRingEquiv
  let _ : Algebra A B := (f.stalkMap z).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap z).hom)
  have : Algebra.EssFiniteType A B := LocallyOfFiniteType.stalkMap f z
  have : Algebra.FormallyUnramified A B := FormallyUnramified.stalkMap (V.ι ≫ πM) z
  refine Place.ramificationIndexAlong_eq_one_of_local_map φ hφ
    (M'.placeOfPoint q) (M.placeOfPoint x)
    (M'.stalkValuationEquiv q) (e.symm.trans (M.stalkValuationEquiv x)) ?_
  intro a
  have eval : algebraMap A B a = e (πM.stalkMap x.val a) :=
    ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp V.ι πM z) a
  erw [eval, RingEquiv.trans_apply, e.symm_apply_apply,
    M.stalkValuationEquiv_coe, M'.stalkValuationEquiv_coe]
  obtain ⟨dense, field⟩ := canonicalOfSquare πM _ hgen
  rw [← πM.functionFieldMap_algebraMap_stalk dense x.val a, field]
  exact M.ffEquiv.symm_apply_apply _

end AlgebraicCurve
