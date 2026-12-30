/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Places.Orders.OrdEqFinset
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ProductFormula

/-! # Principal units and uniqueness of the multiplicative reconstruction -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve

variable {k K l L : Type*} [Field k] [Field K] [Field l] [Field L]
    [Algebra k K] [Algebra l L]

/-- Any nonzero function is a quotient of principal units at two
prescribed distinct places. -/
theorem principalUnit_quotient {v w : Place k K} (h : v ≠ w) {x : K} (hx : x ≠ 0) :
    ∃ y : K, v.HasValue y 1 ∧ w.HasValue (y / x) 1 := by
  classical
  let f (u : Place k K) := if u = v then 1 else x
  let d (u : Place k K) : ℤ := if u = v then 1 else w.ord x + 1
  obtain ⟨y, hy⟩ := Place.exists_forall_adicValuation_sub_eq {v, w} f (fun u ↦ -d u)
  have hv := v.ord_of_valuation (hy v (Finset.mem_insert_self _ _))
  have hw := w.ord_of_valuation (hy w (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  simp only [f, d, ite_eq_left rfl] at hv
  simp only [f, d, ite_eq_right h.symm] at hw
  refine ⟨y, ?_, ?_⟩
  · rw [v.hasValue_iff_vanishesAt_sub, map_one, v.vanishesAt_iff, hv]
    exact Or.inr zero_lt_one
  · rw [w.hasValue_iff_vanishesAt_sub, map_one, w.vanishesAt_iff,
      div_sub_one hx]
    by_cases hz : y - x = 0
    · exact Or.inl (by rw [hz, zero_div])
    right
    rw [div_eq_mul_inv, w.ord_mul hz (inv_ne_zero hx), hw, w.ord_inv]
    omega

variable [HasPrincipalDivisors l L]

/-- A function is pinned down by its divisor and the value one at a
single place of finite residue degree. -/
theorem eq_of_ord_and_principalUnit {v : Place l L} [Module.Finite l v.ResidueField]
    {x y : L} (hx : v.HasValue x 1) (hy : v.HasValue y 1)
    (h : ∀ u : Place l L, u.ord x = u.ord y) : x = y := by
  have hx0 := hx.ne_zero one_ne_zero
  have hy0 := hy.ne_zero one_ne_zero
  have hp : v.HasValue (x / y) 1 := by
    simpa only [div_eq_mul_inv, inv_one, mul_one] using hx.mul (hy.inv one_ne_zero)
  rw [v.hasValue_iff_vanishesAt_sub, map_one, v.vanishesAt_iff] at hp
  apply (div_eq_one_iff_eq hy0).mp
  apply sub_eq_zero.mp
  by_contra hn
  have hz := FunctionField.ord_eq_zero_of_forall_ord_nonneg v hn (fun u ↦ by
    apply u.ord_nonneg_of_mem
    apply sub_mem _ (one_mem _)
    apply u.mem_toValuationSubring_of_ord_nonneg
    rw [div_eq_mul_inv, u.ord_mul hx0 (inv_ne_zero hy0), h u, u.ord_inv, add_neg_cancel])
  exact (hp.resolve_left hn).ne' hz

/-- Common orders and preservation of principal units at two places
force two multiplicative maps to agree, also for embeddings in a
finite extension. -/
theorem principalUnit_rigidity {v w : Place k K} (h : v ≠ w)
    {v' w' : Place l L} [Module.Finite l v'.ResidueField] [Module.Finite l w'.ResidueField]
    {f g : K →*₀ L} (hord : ∀ (x : K) (u : Place l L), u.ord (f x) = u.ord (g x))
    (hv : ∀ x, v.HasValue x 1 → v'.HasValue (f x) 1 ∧ v'.HasValue (g x) 1)
    (hw : ∀ x, w.HasValue x 1 → w'.HasValue (f x) 1 ∧ w'.HasValue (g x) 1) (x : K) :
    f x = g x := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  obtain ⟨y, hy, hyx⟩ := principalUnit_quotient h hx
  have he := eq_of_ord_and_principalUnit (hv y hy).1 (hv y hy).2 (hord y)
  have hd := eq_of_ord_and_principalUnit (hw _ hyx).1 (hw _ hyx).2 (hord (y / x))
  have hn := (hw _ hyx).1.ne_zero one_ne_zero
  apply mul_left_cancel₀ hn
  rw [← map_mul, hd, ← map_mul, div_mul_cancel₀ _ hx, he]

end Nyll.NeukirchUchida.Positive
