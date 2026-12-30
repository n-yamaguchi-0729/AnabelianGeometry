/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.AlgebraicCurves.Places.Evaluation.Value
import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-!
# Minimal order in a constant extension

Divide the sum by a coefficient of least order. All ratios are regular,
and one reduces to one. Independence of the new constants makes the
reduced sum nonzero.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.PlaceConstantsValuationBound

open AlgebraicCurve IsLocalRing

namespace W7XChildL

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem exists_digit [IsAlgClosed K] (v : Place K F) [Module.Finite K v.ResidueField]
    {π : v.toValuationSubring} (hπ : Irreducible π) (o : v.toValuationSubring) :
    ∃ a : K, ∃ o' : v.toValuationSubring, o = algebraMap K v.toValuationSubring a + π * o' := by
  have rational : v.IsRational :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := v.ResidueField)).surjective
  have small := v.sub_evalAt_mem_maximalIdeal rational o.property
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at small
  obtain ⟨q, eq⟩ := small
  exact ⟨v.evalAt o.val, q, (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)⟩

end W7XChildL

open W7XChildL

end AlgebraicCurves.Places.Proofs.PlaceConstantsValuationBound

section PublicStatement

open _root_.AlgebraicCurve _root_.IsLocalRing
open _root_.AlgebraicCurves.Places.Proofs.PlaceConstantsValuationBound.W7XChildL
open _root_.AlgebraicCurves.Places.Proofs.PlaceConstantsValuationBound

namespace AlgebraicCurve.Place

theorem ord_sum_algebraMap_mul_le_ord_of_linearIndependent_of_constantFieldExtension
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K'] [IsCurveOver K F] [IsCurveOver K' F']
    (lift : Place K F → Place K' F')
    (hlift_ord : ∀ (P : Place K F) (f : F), (lift P).ord (algebraMap F F' f) = P.ord f)
    (v : Place K F) {ι : Type*} (B : ι → K') (hB : LinearIndependent K B)
    (g : ι →₀ F) (hg : g ≠ 0) :
    (∑ j ∈ g.support, algebraMap K' F' (B j) * algebraMap F F' (g j)) ≠ 0 ∧
    ∀ j ∈ g.support,
      (lift v).ord (∑ j ∈ g.support, algebraMap K' F' (B j) * algebraMap F F' (g j)) ≤
        v.ord (g j) := by
  classical
  let w := lift v
  obtain ⟨i, hi, minimal⟩ := Finset.exists_min_image g.support (fun j => v.ord (g j))
    (Finsupp.support_nonempty_iff.mpr hg)
  have nz := Finsupp.mem_support_iff.mp hi
  let q (j : ι) := g j * (g i)⁻¹
  let c (j : ι) := v.evalAt (q j)
  have ratio (j : ι) (hj : j ∈ g.support) : v.HasValue (q j) (c j) := by
    have mem : q j ∈ v.toValuationSubring := by
      rw [v.integral_iff_order]
      unfold q
      rw [v.ord_mul (Finsupp.mem_support_iff.mp hj) (inv_ne_zero nz), v.ord_inv, ← sub_eq_add_neg]
      exact sub_nonneg.mpr (minimal j hj)
    have rat := v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)
    exact ⟨mem, (v.algebraMap_evalAt rat mem).symm⟩
  have lifted (j : ι) (hj : j ∈ g.support) :
      w.HasValue (algebraMap F F' (q j)) (algebraMap K K' (c j)) := by
    have small := (v.hasValue_iff_vanishesAt_sub _ _).mp (ratio j hj)
    rw [v.vanishesAt_iff] at small
    rw [w.hasValue_iff_vanishesAt_sub, w.vanishesAt_iff, ← IsScalarTower.algebraMap_apply K K' F',
      IsScalarTower.algebraMap_apply K F F', ← map_sub]
    exact small.imp (fun eq => by rw [eq, map_zero]) (fun pos => by
      unfold w
      rw [hlift_ord]
      exact pos)
  let d := ∑ j ∈ g.support, c j • B j
  have residue : d ≠ 0 := by
    intro zero
    have bad := linearIndependent_iff'.mp hB g.support c zero i hi
    rw [show c i = 1 by unfold c q; rw [mul_inv_cancel₀ nz, v.evalAt_one]] at bad
    exact one_ne_zero bad
  let total := ∑ j ∈ g.support, algebraMap K' F' (B j) * algebraMap F F' (g j)
  have normalized : w.HasValue (total * (algebraMap F F' (g i))⁻¹) d := by
    unfold total d
    rw [Finset.sum_mul]
    refine HasValue.sum _ fun j hj => ?_
    have term := (w.hasValue_algebraMap (B j)).mul (lifted j hj)
    rw [Algebra.smul_def, mul_comm (algebraMap K K' (c j)), mul_assoc]
    simpa only [q, map_mul, map_inv₀] using term
  have nonzero := left_ne_zero_of_mul (normalized.ne_zero residue)
  have order := normalized.ord_eq_zero residue
  rw [w.ord_mul nonzero (inv_ne_zero ((map_ne_zero (algebraMap F F')).mpr nz)),
    w.ord_inv, ← sub_eq_add_neg] at order
  have same := (sub_eq_zero.mp order).trans (hlift_ord v (g i))
  exact ⟨nonzero, fun j hj => same.trans_le (minimal j hj)⟩

end AlgebraicCurve.Place

end PublicStatement
end ProofImplementation
