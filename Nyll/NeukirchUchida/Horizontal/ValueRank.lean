/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ValueBasis
public import Mathlib.RingTheory.Valuation.Discrete.Basic

/-!
# Discreteness and indivisible values from integral coordinates
-/

public section

namespace Nyll.NeukirchUchida.Horizontal.ValueBasis

open IsLocalRing

variable {K : Type*} [Field K] {V : ValuationSubring K} {d : ℕ} (b : ValueBasis V d)

include b in
/-- The standard coordinate vectors give a square-independent family. -/
theorem independent : ∃ x : Fin d → Kˣ, SquareIndependent V x := by
  choose u hu using fun i : Fin d ↦ b.surjective (Pi.single i 1)
  refine ⟨fun i ↦ (u i).toMul, ?_⟩
  intro e a he i
  have hv := (b.zero_iff _).mpr he
  simp only [ofMul_mul, ofMul_prod, ofMul_zpow, ofMul_toMul, ofMul_pow, map_add, map_sum,
    map_smul, hu, map_nsmul] at hv
  have hi := congrFun hv i
  simp only [zsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Pi.add_apply, Finset.sum_apply,
    Pi.mul_apply, Pi.intCast_apply, Int.cast_eq, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.ofNat_apply] at hi
  exact ⟨-b.value (Additive.ofMul a) i, by omega⟩

include b in
/-- A nontrivial valuation with integral coordinates has positive rank. -/
theorem positive (hv : V ≠ ⊤) : 0 < d := by
  by_contra! hd
  have : IsEmpty (Fin d) := ⟨fun i ↦ (Nat.not_lt_zero _) (i.isLt.trans_le hd)⟩
  apply hv
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · exact hx ▸ V.zero_mem
  have hu := (b.zero_iff (Units.mk0 x hx)).mp (Subsingleton.elim _ _)
  exact (V.valuation_le_one_iff _).mp ((V.mem_unitGroup_iff _).mp hu).le

include b in
/-- A single coordinate detects divisibility at all nontrivial exponents. -/
theorem indivisible (hv : V ≠ ⊤) :
    ∃ x : Kˣ, ∀ n : ℕ, 1 < n → ¬ ∃ a : Kˣ, x * a ^ n ∈ V.unitGroup := by
  let i : Fin d := ⟨0, b.positive hv⟩
  obtain ⟨x, hx⟩ := b.surjective (fun _ ↦ 1)
  refine ⟨x.toMul, ?_⟩
  rintro n hn ⟨a, ha⟩
  have h := (b.zero_iff _).mpr ha
  rw [ofMul_mul, ofMul_toMul, ofMul_pow, map_add, hx, map_nsmul] at h
  have hi := congrFun h i
  change 1 + n • (b.value (Additive.ofMul a) i) = 0 at hi
  rw [nsmul_eq_mul] at hi
  have hd : (n : ℤ) ∣ 1 :=
    ⟨-b.value (Additive.ofMul a) i, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hi⟩
  exact hn.not_ge (by exact_mod_cast Int.le_of_dvd one_pos hd)

include b in
/-- Rank one gives a principal valuation ring. -/
theorem principal (h : d = 1) (hv : V ≠ ⊤) : IsPrincipalIdealRing V := by
  subst d
  obtain ⟨a, ha⟩ := b.surjective (fun _ ↦ 1)
  let v := V.valuation
  let t : V.ValueGroupˣ := Units.mk0 (v a.toMul) (v.ne_zero_iff.mpr a.toMul.ne_zero)
  have : IsCyclic V.ValueGroupˣ := by
    refine ⟨t, fun z ↦ ?_⟩
    obtain ⟨x, hx⟩ := V.valuation_surjective z
    let y := Units.mk0 x (v.ne_zero_iff.mp (hx.trans_ne z.ne_zero))
    let n := b.value (Additive.ofMul y) 0
    refine ⟨n, Units.ext ?_⟩
    have hu : a.toMul ^ n / y ∈ V.unitGroup := by
      apply (b.zero_iff _).mp
      rw [ofMul_div, ofMul_zpow, ofMul_toMul, map_sub, map_smul, ha, sub_eq_zero]
      ext i
      rw [Subsingleton.elim i 0]
      exact mul_one _
    rw [V.mem_unitGroup_iff, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
      map_div₀, map_zpow₀, div_eq_one_iff_eq (v.ne_zero_iff.mpr y.ne_zero)] at hu
    rw [Units.val_zpow_eq_zpow_val]
    exact hu.trans hx
  have : v.IsNontrivial := not_not.mp (mt V.eq_top_iff.mpr hv)
  rw [← V.valuationSubring_valuation]
  exact Valuation.valuationSubring_isPrincipalIdealRing v

end Nyll.NeukirchUchida.Horizontal.ValueBasis
