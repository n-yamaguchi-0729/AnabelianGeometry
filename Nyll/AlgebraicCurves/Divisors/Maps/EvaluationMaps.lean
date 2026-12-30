/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational
public import Nyll.AlgebraicCurves.Divisors.Maps.MapSupport
public import Nyll.AlgebraicCurves.Places.NormTrace.EvalAtNormEqProdFiber
public import Nyll.AlgebraicCurves.Places.Restriction.PairwiseDisjointFiber
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Evaluation Maps
-/

@[expose] public section

namespace AlgebraicCurve.Place

/-- Evaluation along a field extension agrees with evaluation at the restricted place
when that place is rational. -/
theorem evalAt_algebraMap_eq_evalAt_restrict {K F F' : Type*} [Field K]
  [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsIntegral F F'] (w : Place K F') (hv : (w.restrict F).IsRational) {g : F} (hg : g ∈
  (w.restrict F).toValuationSubring) : w.evalAt (algebraMap F F' g) = (w.restrict F).evalAt g := by
  have lifted : algebraMap F F' g ∈ w.toValuationSubring :=
    (w.mem_restrict_iff (F := F)).mp hg
  rw [w.evalAt_of_mem lifted]
  change w.residueInv (IsLocalRing.residue _ (Place.restrictInclusion F w ⟨g, hg⟩)) = _
  rw [← w.restrictResidueMap_residue (F := F), ← (w.restrict F).algebraMap_evalAt hv hg,
    ← w.algebraMap_residueField_eq (F := F), ← IsScalarTower.algebraMap_apply,
    w.residueInv_algebraMap]

end AlgebraicCurve.Place

namespace AlgebraicCurve.Divisor

/-- Evaluation through an additive map is determined on the point divisors.
Nonvanishing is required on each image before any cancellations occur. -/
theorem evalFun_map_on_points {K E F : Type*} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] (φ : Divisor K E →+ Divisor K F) (D : Divisor K E)
    (f : F) (g : E)
    (units : ∀ v ∈ D.support, ∀ w ∈ (φ (Finsupp.single v 1)).support, w.evalAt f ≠ 0)
    (value : ∀ v ∈ D.support, evalFun f (φ (Finsupp.single v 1)) = v.evalAt g) :
    evalFun f (φ D) = evalFun g D := by
  classical
  let piece (v : Place K E) := φ (Finsupp.single v (D v))
  have spread (s : Finset (Place K E)) (hs : s ⊆ D.support) :
      (∀ w ∈ (∑ v ∈ s, piece v).support, w.evalAt f ≠ 0) ∧
      evalFun f (∑ v ∈ s, piece v) = ∏ v ∈ s, v.evalAt g ^ D v := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.prod_empty, evalFun_zero, Finsupp.support_zero]
      exact ⟨fun _ hw => (Finset.notMem_empty _ hw).elim, rfl⟩
    | insert v s fresh ih =>
      have hv := hs (Finset.mem_insert_self v s)
      obtain ⟨safe, product⟩ := ih (fun _ hw => hs (Finset.mem_insert_of_mem hw))
      have power : piece v = D v • φ (Finsupp.single v 1) := by
        unfold piece
        rw [← Finsupp.smul_single_one v (D v), map_zsmul]
      have here (w : Place K F) (hw : w ∈ (piece v).support) : w.evalAt f ≠ 0 := by
        rw [power] at hw
        exact units v hv w (Finsupp.support_smul hw)
      rw [Finset.sum_insert fresh, Finset.prod_insert fresh]
      constructor
      · intro w hw
        exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (here w) (safe w)
      · rw [evalFun_add_of_forall_ne_zero f here safe, product, power,
          evalFun_zsmul_divisor, value v hv]
  have decompose : φ D = ∑ v ∈ D.support, piece v := by
    simpa only [piece, Finsupp.sum, map_sum] using congrArg φ (Finsupp.sum_single D).symm
  rw [decompose, evalFun_def g]
  exact (spread D.support (fun _ h => h)).2

theorem evalFun_algebraMap_pushforward {K F F' : Type*} [Field K]
  [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsIntegral F F'] {g : F} (hg : g ≠ 0) (D : Divisor K F') (hratw : ∀ w ∈ D.support,
  Place.IsRational w) (hratv : ∀ w ∈ D.support, (w.restrict F).IsRational) (hord : ∀ w ∈ D.support,
  (w.restrict F).ord g = 0) : Divisor.evalFun (algebraMap F F' g) D = Divisor.evalFun g
  (Divisor.pushforward F D) := by
  symm
  apply evalFun_map_on_points (pushforward F) D g (algebraMap F F' g)
  · intro w hw v hv
    rw [pushforward_single] at hv
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]
    exact (w.restrict F).evalAt_ne_zero (hratv w hw) hg (hord w hw)
  · intro w hw
    rw [pushforward_single, evalFun_single,
      ((w.isRational_iff_restrict_and_inertiaDeg_one (F := F)).mp (hratw w hw)).2, Nat.cast_one,
        mul_one, zpow_one]
    exact (w.evalAt_algebraMap_eq_evalAt_restrict (hratv w hw)
      ((w.restrict F).mem_of_ord_nonneg hg (hord w hw).ge)).symm

theorem evalFun_pullback {K F F' : Type*} [Field K] [Field F] [Field
  F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F']
  [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F'] {f : F'} (hf : f ≠ 0) (E : Divisor K F)
  (hrat : ∀ v ∈ E.support, Place.IsRational v) (hratw : ∀ v ∈ E.support, ∀ w ∈ v.fiber F',
  Place.IsRational w) (hord : ∀ v ∈ E.support, ∀ w ∈ v.fiber F', w.ord f = 0) : Divisor.evalFun f
  (Divisor.pullback F' E) = Divisor.evalFun (Algebra.norm F f) E := by
  classical
  have fibre (v : Place K F) :
      (pullback F' (Finsupp.single v 1)).support = v.fiber F' := by
    rw [support_pullback_eq_biUnion, Finsupp.support_single _ one_ne_zero, Finset.singleton_biUnion]
  apply evalFun_map_on_points (pullback F') E f (Algebra.norm F f)
  · intro v hv w hw
    rw [fibre v] at hw
    exact w.evalAt_ne_zero (hratw v hv w hw) hf (hord v hv w hw)
  · intro v hv
    rw [evalFun_def, fibre v, v.evalAt_norm_eq_prod_fiber f hf (hrat v hv)
      (hratw v hv) (hord v hv)]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [pullback_single_apply_of_restrict_eq (Place.mem_fiber.mp hw), one_mul, zpow_natCast]

end AlgebraicCurve.Divisor
