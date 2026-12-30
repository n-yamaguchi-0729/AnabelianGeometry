/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.Integral

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.FunctionFields.AlgebraTensorIsFieldSeparable

import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic

/-! # Independence over an algebraic extension of the constants

Algebraic functions have trivial divisor. Consequently the hypothesis on global sections
gives the relative closure criterion for the tensor product, hence linear disjointness of
the two embedded fields.
-/

public section

namespace AlgebraicCurves.FunctionFields.Proofs
namespace LinearIndependent_algebraMap_of_constantsAreBase_of_isAlgebraic

open AlgebraicCurve

theorem LdCab.mem_range_of_isAlgebraic {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hC : AlgebraicCurve.ConstantsAreBase K F) (y : F) (hy : IsAlgebraic K y) :
    y ∈ (algebraMap K F).range := by
  have regular : y ∈ LSpace (0 : Divisor K F) := by
    apply mem_lSpace_iff_ord.mpr
    refine Or.inr fun v => ?_
    rw [zero_apply, neg_zero, v.ord_eq_zero_of_isAlgebraic hy]
  rw [hC] at regular
  exact LinearMap.mem_range.mp regular

theorem _root_.AlgebraicCurve.disjoint_constant_images
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [Algebra.IsSeparable K K']
    (closed : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) :
    (IsScalarTower.toAlgHom K F F').fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom K K' F').fieldRange :=
  IntermediateField.LinearDisjoint.of_isField'
    (Algebra.TensorProduct.isField_of_isSeparable_of_forall_isAlgebraic_mem_range K F K' closed)
    _ _

theorem _root_.AlgebraicCurve.linearIndependent_of_disjoint_images
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    (disjoint : (IsScalarTower.toAlgHom K F F').fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom K K' F').fieldRange)
    {ι : Type*} {b : ι → F} (hb : LinearIndependent K b) :
    LinearIndependent K' (fun i => algebraMap F F' (b i)) := by
  let f := IsScalarTower.toAlgHom K F F'
  let g := IsScalarTower.toAlgHom K K' F'
  let e := AlgEquiv.ofInjectiveField g
  let d := AlgEquiv.ofInjectiveField f
  have independent := disjoint.symm.linearIndependent_right
    (hb.map' d.toLinearEquiv.toLinearMap d.toLinearEquiv.ker)
  exact independent.map_of_injective_injectiveₛ e (AddMonoidHom.id F') e.injective
    Function.injective_id (fun r x => by
      change (e r) • x = r • x
      exact (Algebra.smul_def (e r) x).trans (Algebra.smul_def r x).symm)

theorem _root_.AlgebraicCurve.linearIndependent_algebraMap_of_constantsAreBase_of_isAlgebraic
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [PerfectField K] [Algebra.IsAlgebraic K K']
    (hC : AlgebraicCurve.ConstantsAreBase K F)
    {ι : Type*} {b : ι → F} (hb : LinearIndependent K b) :
    LinearIndependent K' (fun i => algebraMap F F' (b i)) := by
  have : Algebra.IsSeparable K K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact AlgebraicCurve.linearIndependent_of_disjoint_images K F K' F'
    (AlgebraicCurve.disjoint_constant_images K F K' F' (LdCab.mem_range_of_isAlgebraic hC)) hb

end LinearIndependent_algebraMap_of_constantsAreBase_of_isAlgebraic
end AlgebraicCurves.FunctionFields.Proofs
