/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Dual-number points at a full set of roots -/

public section

namespace Algebra.FiniteFibre

open Polynomial

variable {K : Type*} [Field K] {p : K[X]} {s : Finset K}

theorem card_le_natDegree (hp : p.Monic) (hs : ∀ t ∈ s, p.eval t = 0) :
    s.card ≤ p.natDegree :=
  card_le_degree_of_subset_roots fun t ht => (mem_roots hp.ne_zero).mpr (hs t ht)

private theorem product_of_full_roots (hp : p.Monic) (hs : ∀ t ∈ s, p.eval t = 0)
    (hd : p.natDegree ≤ s.card) : (∏ t ∈ s, (X - C t : K[X])) = p := by
  have hr : p.roots = s.val := roots_eq_of_natDegree_le_card_of_ne_zero hs hd hp.ne_zero
  have hc : p.roots.card = p.natDegree := by
    rw [hr]
    exact (card_le_natDegree hp hs).antisymm hd
  have he := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hc
  rw [hr] at he
  exact he

/-- A lift of a simple root to the dual numbers equals the constant lift. -/
theorem dual_eq_of_full_roots (hp : p.Monic) (hs : ∀ t ∈ s, p.eval t = 0)
    (hd : p.natDegree ≤ s.card) (z : DualNumber K) (hz : z.fst ∈ s) (he : aeval z p = 0) :
    z = algebraMap K (DualNumber K) z.fst := by
  classical
  let f : K → DualNumber K := fun t => z - algebraMap K (DualNumber K) t
  have hprod : ∏ t ∈ s, f t = 0 := by
    rw [← product_of_full_roots hp hs hd, map_prod] at he
    simpa only [map_sub, aeval_X, aeval_C] using he
  have hu : IsUnit (∏ t ∈ s.erase z.fst, f t) := by
    refine IsUnit.prod_iff.mpr fun t ht => ?_
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    change z.fst - t ≠ 0
    exact sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm
  rw [← Finset.mul_prod_erase s f hz] at hprod
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp hprod)

end Algebra.FiniteFibre
