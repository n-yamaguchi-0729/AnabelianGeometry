/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Refinement
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Independent values and transcendence degree

Distinct monomial values preclude polynomial relations. A family independent
modulo squares has independent values. At maximal rank the unit group is
characterized by the absence of additional independent directions.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing

variable {K ι : Type*} [Field K] [Fintype ι] {V : ValuationSubring K} {x : ι → Kˣ}

/-- Multiplicative independence in the value group. -/
def ValueIndependent (V : ValuationSubring K) (x : ι → Kˣ) : Prop :=
  ∀ e : ι → ℤ, (∏ i, x i ^ e i) ∈ V.unitGroup → ∀ i, e i = 0

/-- Independence modulo squares in the value group. -/
def SquareIndependent (V : ValuationSubring K) (x : ι → Kˣ) : Prop :=
  ∀ (e : ι → ℤ) (a : Kˣ), (∏ i, x i ^ e i) * a ^ 2 ∈ V.unitGroup → ∀ i, 2 ∣ e i

open MvPolynomial in
/-- Independent values give independence over a trivially valued subfield. -/
theorem ValueIndependent.algebraicIndependent (k : Type*) [Field k] [Algebra k K]
    [V.valuation.IsTrivialOn k] (h : ValueIndependent V x) :
    AlgebraicIndependent k (fun i ↦ (x i : K)) := by
  classical
  let v := V.valuation
  let f := fun i ↦ (x i : K)
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hne
  obtain ⟨k, hk⟩ := support_nonempty.mpr hne
  let b (d : ι →₀ ℕ) := ∏ i, x i ^ d i
  let t (d : ι →₀ ℕ) := aeval f (monomial d (p.coeff d))
  have ht (d) (hd : d ∈ p.support) : v (t d) = v (b d) := by
    unfold t b
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_mul,
      Valuation.IsTrivialOn.eq_one _ (mem_support_iff.mp hd), one_mul]
    simp only [map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val, f]
  have hs : v (∑ d ∈ p.support, t d) = 0 := by
    unfold t
    rw [← map_sum, ← p.as_sum, hp, map_zero]
  obtain ⟨d, hd, e, he, hne, _, _, hde⟩ := v.exists_map_eq_of_map_sum_eq_zero hk
    ((ht k hk).trans_ne (v.ne_zero_iff.mpr (b k).ne_zero)) hs
  rw [ht d hd, ht e he] at hde
  have hu : (∏ i, x i ^ ((d i : ℤ) - e i)) ∈ V.unitGroup := by
    simp only [zpow_sub, zpow_natCast, ← div_eq_mul_inv, Finset.prod_div_distrib]
    rw [V.mem_unitGroup_iff, Units.val_div_eq_div_val, map_div₀]
    exact (div_eq_one_iff_eq (v.ne_zero_iff.mpr (b e).ne_zero)).mpr hde
  exact hne (Finsupp.ext fun i ↦ Int.ofNat_inj.mp (sub_eq_zero.mp (h _ hu i)))

/-- Square testing suffices modulo a subgroup closed under dyadic roots. -/
theorem independent_mod_of_square_test {S : Subgroup Kˣ}
    (hs : ∀ a : Kˣ, ∀ n : ℕ, a ^ 2 ^ n ∈ S → a ∈ S)
    (h : ∀ e : ι → ℤ, (∏ i, x i ^ e i) ∈ S → ∀ i, 2 ∣ e i)
    (e : ι → ℤ) (he : (∏ i, x i ^ e i) ∈ S) : ∀ i, e i = 0 := by
  have hd (k : ℕ) : ∀ i, (2 : ℤ) ^ k ∣ e i := by
    induction k with
    | zero => simp only [pow_zero, isUnit_one, IsUnit.dvd, implies_true]
    | succ k ih =>
      choose b hb using ih
      have hu : (∏ i, x i ^ b i) ^ 2 ^ k ∈ S := by
        rw [← Finset.prod_pow]
        simpa only [hb, ← zpow_natCast, ← zpow_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_comm (2 ^ k : ℤ)] using he
      intro i
      rw [hb i, pow_succ]
      exact mul_dvd_mul_left _ (h b (hs _ _ hu) i)
  intro i
  by_contra hi
  apply (e i).natAbs.lt_two_pow_self.not_ge
  simpa using Int.natAbs_le_of_dvd_ne_zero (hd (e i).natAbs i) hi

/-- Independence modulo squares implies independence in the full value group. -/
theorem SquareIndependent.independent (h : SquareIndependent V x) : ValueIndependent V x := by
  apply independent_mod_of_square_test (S := V.unitGroup) (x := x)
  · intro a n hn
    rwa [V.mem_unitGroup_iff, Units.val_pow_eq_pow_val, map_pow,
      pow_eq_one_iff_of_nonneg zero_le (by positivity : (2 : ℕ) ^ n ≠ 0)] at hn
  intro e he
  exact h e 1 (by rw [one_pow, mul_one]; exact he)

variable {d : ℕ} {u : Fin d → Kˣ} [CharZero K] [CharZero (ResidueField V)]

/-- A family of independent values bounds transcendence degree from below. -/
theorem ValueIndependent.le_trdeg (h : ValueIndependent V u) :
    d ≤ Algebra.trdeg ℚ K := by
  have := isTrivialOn_rat V
  simpa using (h.algebraicIndependent ℚ).lift_cardinalMk_le_trdeg

/-- A subgroup containing the units whose quotient still has maximal
rank cannot contain any additional elements. -/
theorem unitGroup_eq_of_rank {S : Subgroup Kˣ} (hle : V.unitGroup ≤ S)
    (hu : ∀ e : Fin d → ℤ, (∏ i, u i ^ e i) ∈ S → ∀ i, e i = 0)
    (hd : Algebra.trdeg ℚ K ≤ d) : V.unitGroup = S := by
  apply le_antisymm hle
  intro z hz
  by_contra hn
  suffices ValueIndependent V (Fin.cons z u : Fin (d + 1) → Kˣ) by
    have ht := this.le_trdeg.trans hd
    simp only [Nat.cast_add, Nat.cast_one, Cardinal.natCast_add_one_le_iff, lt_self_iff_false] at ht
  intro e he
  rw [Fin.prod_univ_succ] at he
  simp only [Fin.cons_zero, Fin.cons_succ] at he
  have ht : ∀ i : Fin d, e i.succ = 0 :=
    hu _ ((S.mul_mem_cancel_left (S.zpow_mem hz (e 0))).mp (hle he))
  refine Fin.cases ?_ ht
  simp only [ht, zpow_zero, Finset.prod_const_one, mul_one, V.mem_unitGroup_iff,
    Units.val_zpow_eq_zpow_val, map_zpow₀] at he
  exact (zpow_eq_one_iff_right₀ zero_le (show V.valuation z ≠ 1 from hn)).mp he

end Nyll.NeukirchUchida.Horizontal
