/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.WeilDifferentialRankOne

/-! # Rank of Weil differentials over a full field of constants -/

public section

open AlgebraicCurve

theorem AlgebraicCurve.weilDifferentialRankOne_of_isCurveOver {K : Type*} {F : Type*}
  [Field K] [Field F] [Algebra K F] [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
  (hC : ConstantsAreBase K F) :
    WeilDifferentialRankOne K F :=
  weilDifferentialRankOne_of_stichtenothGenusExists (stichtenothGenusExists_of_isCurveOver hC)
