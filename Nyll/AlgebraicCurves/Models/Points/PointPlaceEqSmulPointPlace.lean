/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear

import Nyll.AlgebraicCurves.Models.Points.PointPlaceCompEqCongrRingEquiv

/-! # Semilinear transport of image places -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

namespace AlgebraicCurve.CurveModel

theorem pointEquivPlace_eq_smul_pointEquivPlace_of_fromSpecStalk_comp_eq_of_apply_closedPoint_eq
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) (g : SemilinearAut K L)
    (θ : M.C ⟶ M.C) [IsIso θ]
    (hθgen : M.C.fromSpecStalk (genericPoint M.C) ≫ θ =
      Spec.map (CommRingCat.ofHom
        (M.ffEquiv.toRingHom.comp ((SemilinearAut.toRingAut g).symm.toRingHom.comp
          M.ffEquiv.symm.toRingHom))) ≫
        M.C.fromSpecStalk (genericPoint M.C))
    (x x' : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (hxx' : x'.val.base (IsLocalRing.closedPoint K) =
      θ.base (x.val.base (IsLocalRing.closedPoint K))) :
    M.pointEquivPlace x' = g • M.pointEquivPlace x := by
  refine imagePlaceOfSquare M M θ (SemilinearAut.toRingAut g).symm.toRingHom hθgen
    x x' hxx' _ ?_
  intro b hb
  rw [SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, SemilinearAut.inv_smul_def]
  exact hb

end AlgebraicCurve.CurveModel
