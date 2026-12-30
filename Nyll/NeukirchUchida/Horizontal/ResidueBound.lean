/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ValueRank
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Residue dimension of a discrete coarsening

A discrete coarsening removes at most one independent direction. The
remaining directions become algebraically independent in its residue.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing ValuationSubring

variable {K : Type*} [Field K] {V W : ValuationSubring K} {d : ℕ}

private theorem independent_permute {x : Fin d → Kˣ} (h : ValueIndependent V x)
    (σ : Equiv.Perm (Fin d)) : ValueIndependent V (x ∘ σ) := by
  intro e he i
  have hu : (∏ j, x j ^ e (σ.symm j)) ∈ V.unitGroup := by
    rw [← Equiv.prod_comp σ]
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using he
  simpa using h _ hu (σ i)

private theorem independent_tail {x : Fin (d + 1) → Kˣ} (h : ValueIndependent V x)
    (m : ℤ) (hm : m ≠ 0) (a : Fin d → ℤ) :
    ValueIndependent V (fun i ↦ x i.succ ^ m / x 0 ^ a i) := by
  intro e he
  simp only [div_zpow, ← zpow_mul, Finset.prod_div_distrib] at he
  have hp : (∏ i, x 0 ^ (a i * e i)) ∈ Subgroup.zpowers (x 0) :=
    (Subgroup.zpowers _).prod_mem fun i _ ↦ ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hp
  let b : Fin (d + 1) → ℤ := Fin.cons (-k) (fun i ↦ m * e i)
  have hb : (∏ i, x i ^ b i) ∈ V.unitGroup := by
    rw [Fin.prod_univ_succ]
    simp only [b, Fin.cons_zero, Fin.cons_succ, zpow_neg, hk]
    rw [mul_comm, ← div_eq_mul_inv]
    exact he
  intro i
  exact (mul_eq_zero.mp (show m * e i = 0 from h b hb i.succ)).resolve_left hm

private theorem independent_units {x : Fin (d + 1) → Kˣ} (h : ValueIndependent V x)
    (b : ValueBasis W 1) :
    ∃ y : Fin d → Kˣ, ValueIndependent V y ∧ ∀ i, y i ∈ W.unitGroup := by
  by_cases ha : ∀ i, x i ∈ W.unitGroup
  · refine ⟨_, independent_tail h 1 one_ne_zero (fun _ ↦ 0), fun i ↦ ?_⟩
    simpa using ha i.succ
  push Not at ha
  obtain ⟨j, hj⟩ := ha
  let u := x ∘ Equiv.swap 0 j
  let f (i) := b.value (Additive.ofMul (u i)) 0
  have hf : f 0 ≠ 0 := by
    intro h0
    have hu : u 0 ∈ W.unitGroup := by
      rw [← b.zero_iff]
      exact funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0
    exact hj (by simpa [u] using hu)
  refine ⟨_, independent_tail (independent_permute h (Equiv.swap 0 j))
    (f 0) hf (fun i ↦ f i.succ), fun i ↦ ?_⟩
  rw [← b.zero_iff, ofMul_div, ofMul_zpow, ofMul_zpow, map_sub, map_smul, map_smul,
    sub_eq_zero]
  ext k
  rw [Subsingleton.elim k 0]
  exact mul_comm (f 0) (f i.succ)

variable [CharZero K] [CharZero (ResidueField V)] [CharZero (ResidueField W)]

open MvPolynomial in
/-- A family with independent values at a refinement and trivial value at the
coarsening yields algebraically independent elements in the coarser residue. -/
theorem ValueIndependent.residue_independent {x : Fin d → Kˣ} (h : ValueIndependent V x)
    (hle : V ≤ W) (hu : ∀ i, x i ∈ W.unitGroup) :
    ∃ y : Fin d → ResidueField W, AlgebraicIndependent ℚ y := by
  have := isTrivialOn_rat W
  let a (i) : W := ⟨x i, (W.valuation_le_one_iff _).mp ((W.mem_unitGroup_iff _).mp (hu i)).le⟩
  let r := (residue W).toRatAlgHom
  let f := W.subtype.toRatAlgHom
  refine ⟨fun i ↦ r (a i), algebraicIndependent_iff.mpr fun p hp ↦ ?_⟩
  by_contra hn
  obtain ⟨e, he⟩ := monomial_value h hn
  let b := ∏ i, x i ^ e i
  have hb : b ∈ W.unitGroup := W.unitGroup.prod_mem fun i _ ↦ W.unitGroup.pow_mem (hu i) _
  let c := aeval a p
  have hc : V.valuation (c : K) = V.valuation b := by
    change V.valuation (f (aeval a p)) = _
    rw [comp_aeval_apply]
    exact he
  let z := Units.mk0 (c : K)
    (V.valuation.ne_zero_iff.mp (hc.trans_ne (V.valuation.ne_zero_iff.mpr b.ne_zero)))
  have hz : z / b ∈ V.unitGroup := by
    rw [V.mem_unitGroup_iff, Units.val_div_eq_div_val, map_div₀]
    exact (div_eq_one_iff_eq (V.valuation.ne_zero_iff.mpr b.ne_zero)).mpr hc
  have hw : z ∈ W.unitGroup := by
    simpa using W.unitGroup.mul_mem (unitGroup_le_unitGroup.mpr hle hz) hb
  rw [← comp_aeval_apply a r] at hp
  exact ((residue_ne_zero_iff_isUnit _).mpr ((W.valuation_eq_one_iff c).mpr hw)) hp

/-- The residue field of a discrete coarsening retains all but one direction. -/
theorem ValueIndependent.coarsening_lower {x : Fin (d + 1) → Kˣ} (h : ValueIndependent V x)
    (hle : V ≤ W) (b : ValueBasis W 1) : d ≤ Algebra.trdeg ℚ (ResidueField W) := by
  obtain ⟨y, hy, hu⟩ := independent_units h b
  obtain ⟨z, hz⟩ := hy.residue_independent hle hu
  simpa using hz.lift_cardinalMk_le_trdeg

end Nyll.NeukirchUchida.Horizontal
