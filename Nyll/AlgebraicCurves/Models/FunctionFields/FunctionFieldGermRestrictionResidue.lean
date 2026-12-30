/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic

import Nyll.AlgebraicCurves.Models.Points.FieldEquivSymmMemEvalAtPointPlaceEqStalkClosedPointTo

/-! # Evaluating a regular section by restriction to the point -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicCurve.CurveModel

theorem ffEquiv_symm_germToFunctionField_mem_and_sub_algebraMap_appLE_mem_nonunits_pointEquivPlace
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) (U : M.C.Opens) [Nonempty (Scheme.Opens.toScheme U)] (s : Γ(M.C, U))
    (z : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) (hz : ⊤ ≤ z.val ⁻¹ᵁ U) :
    M.ffEquiv.symm (M.C.germToFunctionField U s) ∈ (M.pointEquivPlace z).toValuationSubring ∧
    M.ffEquiv.symm (M.C.germToFunctionField U s) -
        algebraMap K L ((Scheme.ΓSpecIso (CommRingCat.of K)).hom (z.val.appLE U ⊤ hz s)) ∈
      (M.pointEquivPlace z).toValuationSubring.nonunits := by
  have mem : z.val (IsLocalRing.closedPoint K) ∈ U := hz (Set.mem_univ _)
  have read : M.C.presheaf.germ U _ mem ≫ Scheme.stalkClosedPointTo z.val =
      z.val.appLE U ⊤ hz ≫ (Scheme.ΓSpecIso (.of K)).hom := by
    simpa only [Scheme.Hom.appLE, Category.assoc, Iso.trans_hom, Functor.mapIso_hom,
      Iso.op_hom, eqToIso.hom] using! Scheme.germ_stalkClosedPointTo z.val U mem
  have value := M.valueOfStalk z (M.C.presheaf.germ U _ mem s)
  have atPoint := ConcreteCategory.congr_hom read s
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at atPoint
  rw [M.C.algebraMap_germ_eq_germToFunctionField mem, atPoint] at value
  refine ⟨value.mem, ?_⟩
  obtain ⟨h, hm⟩ := (Place.hasValue_iff_vanishesAt_sub _ _ _).mp value
  exact (M.pointEquivPlace z).toValuationSubring.coe_mem_nonunits_iff.mpr hm

end AlgebraicCurve.CurveModel
