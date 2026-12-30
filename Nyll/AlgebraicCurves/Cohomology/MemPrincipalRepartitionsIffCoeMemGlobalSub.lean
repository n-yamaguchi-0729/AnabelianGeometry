module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

/-!
# Mem principal Repartitions iff coe mem global Sub
-/

public section

/-- Bounded repartitions and bounded adeles impose the same pointwise valuation bounds. -/
theorem AlgebraicCurve.mem_repartitionsOf_iff_coe_mem_adeleBdd {K F : Type*} [Field K]
    [Field F] [Algebra K F] {D : AlgebraicCurve.Divisor K F}
    {α : ↥(AlgebraicCurve.repartitions K F)} :
    α ∈ AlgebraicCurve.repartitionsOf D ↔
      (α : AlgebraicCurve.Place K F → F) ∈ AlgebraicCurve.adeleBdd D :=
  AlgebraicCurve.mem_adeleBdd.symm

open AlgebraicCurve in
theorem AlgebraicCurve.mem_principalRepartitions_iff_coe_mem_globalSub {K F : Type*} [Field
  K] [Field F] [Algebra K F] {α : ↥(repartitions K F)} :
    α ∈ principalRepartitions K F ↔ (α : Place K F → F) ∈ globalSub K F := by
  change (∃ f : F, algebraMap F ↥(repartitions K F) f = α) ↔
    ∃ f : F, diagonalHom K F f = (α : Place K F → F)
  exact exists_congr fun _ => Subtype.ext_iff
