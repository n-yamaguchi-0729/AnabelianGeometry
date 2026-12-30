/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Refinement
public import Nyll.AlgebraicCurves.Places.Rational.Basic

/-! # Independent values modulo a power on a flag of places -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

open ValuationSubring IsLocalRing AlgebraicCurve

variable {K : Type*} [Field K] {d n : ℕ}

/-- Independence of a finite family of values modulo the subgroup of
`n`-th powers. The valuation may have arbitrary rank. -/
def IndependentValuesMod (V : ValuationSubring K) (n : ℕ) (x : Fin d → Kˣ) : Prop :=
  ∀ (e : Fin d → ℤ) (a : Kˣ), (∏ i, x i ^ e i) * a ^ n ∈ V.unitGroup →
    ∀ i, (n : ℤ) ∣ e i

private theorem unit_test (V : ValuationSubring K) (x : Kˣ) :
    x ∈ V.unitGroup ↔ (x : K) ∈ V ∧ ((x⁻¹ : Kˣ) : K) ∈ V := by
  rw [mem_unitGroup_iff, le_antisymm_iff, V.valuation_le_one_iff, Units.val_inv_eq_inv_val,
    V.valuation.one_le_val_iff x.ne_zero, V.valuation_le_one_iff]

private theorem reduce_power {U V : ValuationSubring K} {W : ValuationSubring (ResidueField V)}
    (hle : U ≤ V) (he : ∀ z : V, (z : K) ∈ U ↔ residue V z ∈ W)
    (hn : n ≠ 0) (x : V.unitGroup) (y : Kˣ) (hy : x.val * y ^ n ∈ U.unitGroup) :
    ∃ a : (ResidueField V)ˣ, V.unitGroupToResidueFieldUnits x * a ^ n ∈ W.unitGroup := by
  have hd : y ∈ V.unitGroup := by
    have hxy : x.val * y ^ n ∈ V.unitGroup := unitGroup_le_unitGroup.mpr hle hy
    have hv : V.valuation x.val = 1 := x.property
    rw [mem_unitGroup_iff, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hv,
      one_mul] at hxy
    exact (pow_eq_one_iff_of_nonneg zero_le hn).mp hxy
  let b : V.unitGroup := ⟨y, hd⟩
  let z := x * b ^ n
  refine ⟨V.unitGroupToResidueFieldUnits b, ?_⟩
  rw [← map_pow, ← map_mul, unit_test, ← map_inv]
  rw [unit_test] at hy
  exact ⟨(he (V.unitGroupMulEquiv z)).mp hy.1, (he (V.unitGroupMulEquiv z⁻¹)).mp hy.2⟩

variable {k : Type*} [Field k] [Algebra k K] {v : Place k K}

local notation "V" => v.toValuationSubring

private theorem ord_unit (x : Kˣ) (hx : x ∈ (V).unitGroup) : v.ord x = 0 := by
  rw [v.ord_eq_zero_iff_adicValuation_eq_one x.ne_zero, ← Valuation.mem_unitGroup_iff,
    v.adicValuation_valuationSubring]
  exact hx

private theorem first_exponent (π : Kˣ) (hπ : v.ord π = 1)
    (b : (V).unitGroup) (m : ℤ) (a : Kˣ) (h : π ^ m * b.val * a ^ n ∈ (V).unitGroup) :
    (n : ℤ) ∣ m := by
  have ho := ord_unit (v := v) _ h
  rw [Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_pow_eq_pow_val, ← zpow_natCast, v.ord_mul
      (mul_ne_zero (zpow_ne_zero _ π.ne_zero) b.val.ne_zero) (zpow_ne_zero _ a.ne_zero),
    v.ord_mul (zpow_ne_zero _ π.ne_zero) b.val.ne_zero, v.ord_zpow, v.ord_zpow, hπ,
    ord_unit (v := v) _ b.property, mul_one, add_zero] at ho
  exact ⟨-v.ord a, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left ho⟩

/-- Each additional discrete place adds an independent coordinate. -/
theorem IndependentValuesMod.refine (hn : n ≠ 0) {U : ValuationSubring K}
    {W : ValuationSubring (ResidueField V)} (hle : U ≤ V)
    (he : ∀ a : V, (a : K) ∈ U ↔ residue V a ∈ W)
    {x : Fin d → (ResidueField V)ˣ} (hx : IndependentValuesMod W n x) :
    ∃ y : Fin (d + 1) → Kˣ, IndependentValuesMod U n y := by
  obtain ⟨z, hz⟩ := v.exists_ord_eq_one
  let π := Units.mk0 z (show z ≠ 0 from fun e ↦ zero_ne_one (v.ord_zero.symm.trans (e ▸ hz)))
  choose t ht using fun i ↦ (V).surjective_unitGroupToResidueFieldUnits (x i)
  refine ⟨Fin.cons π (fun i ↦ (t i).val), ?_⟩
  intro e a ha
  rw [Fin.prod_univ_succ] at ha
  simp only [Fin.cons_zero, Fin.cons_succ] at ha
  let b := ∏ i, t i ^ e i.succ
  have hb : b.val = ∏ i, (t i).val ^ e i.succ := by
    simp only [Subgroup.val_finsetProd, SubgroupClass.coe_zpow, b]
  rw [← hb] at ha
  have hd := first_exponent (v := v) (n := n) π hz b (e 0) a (unitGroup_le_unitGroup.mpr hle ha)
  refine Fin.cases hd ?_
  obtain ⟨m, hm⟩ := hd
  have hbu : b.val * (π ^ m * a) ^ n ∈ U.unitGroup := by
    rw [mul_pow, ← mul_assoc, mul_comm b.val, ← zpow_natCast, ← zpow_mul, mul_comm m]
    rw [hm] at ha
    exact ha
  obtain ⟨c, hc⟩ := reduce_power hle he hn b _ hbu
  simp only [b, map_prod, map_zpow, ht] at hc
  exact hx _ c hc

end Nyll.NeukirchUchida.Positive
