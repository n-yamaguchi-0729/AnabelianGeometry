/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.IndependentValues
public import Nyll.NeukirchUchida.Horizontal.EvenAt
public import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-!
# Independent values on flags

Lift independent values from the residue field and adjoin a uniformizer of
the coarser discrete valuation. This increases the rank by one.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing ValuationSubring WithZero

variable {K : Type*} [Field K] {d : ℕ} {v : Valuation K ℤᵐ⁰} {U : ValuationSubring K}

local notation "V" => v.valuationSubring

private theorem even_exponent (π : Kˣ) (hπ : v π = exp 1) (b : (V).unitGroup)
    (m : ℤ) (h : EvenAt V (π ^ m * b.val)) : 2 ∣ m := by
  obtain ⟨a, ha⟩ := h
  have hb : v b.val = 1 := by
    rw [← Valuation.mem_unitGroup_iff]
    exact b.property
  rw [Valuation.mem_unitGroup_iff, Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_pow_eq_pow_val, map_mul, map_mul, map_zpow₀, map_pow, hb, mul_one, hπ] at ha
  have he := congrArg log ha
  rw [log_mul (zpow_ne_zero _ exp_ne_zero) (pow_ne_zero _ (v.ne_zero_iff.mpr a.ne_zero)),
    log_zpow, log_exp, zsmul_eq_mul, mul_one, log_pow, nsmul_eq_mul, Nat.cast_ofNat, log_one] at he
  exact ⟨-log (v a), by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left he⟩

/-- Each refinement by a residue valuation adds the independent values of
the residue field to the rank of a discrete valuation. -/
theorem squareIndependent_refine (hv : Function.Surjective v)
    (W : ValuationSubring (ResidueField V)) (hle : U ≤ V)
    (he : ∀ a : V, (a : K) ∈ U ↔ residue V a ∈ W)
    {x : Fin d → (ResidueField V)ˣ} (hx : SquareIndependent W x) :
    ∃ y : Fin (d + 1) → Kˣ, SquareIndependent U y := by
  obtain ⟨z, hz⟩ := hv (exp 1)
  let π := Units.mk0 z (v.ne_zero_iff.mp (hz.trans_ne exp_ne_zero))
  choose t ht using fun i ↦ (V).surjective_unitGroupToResidueFieldUnits (x i)
  refine ⟨Fin.cons π (fun i ↦ (t i).val), ?_⟩
  intro e a ha
  rw [Fin.prod_univ_succ] at ha
  simp only [Fin.cons_zero, Fin.cons_succ] at ha
  let b := ∏ i, t i ^ e i.succ
  have hb : b.val = ∏ i, (t i).val ^ e i.succ := by simp only [Subgroup.val_finsetProd,
    SubgroupClass.coe_zpow, b]
  rw [← hb] at ha
  have hd := even_exponent π hz b (e 0) ⟨a, unitGroup_le_unitGroup.mpr hle ha⟩
  refine Fin.cases hd ?_
  obtain ⟨m, hm⟩ := hd
  have hbu : EvenAt U b.val := by
    refine ⟨π ^ m * a, ?_⟩
    rw [mul_pow, ← mul_assoc, mul_comm b.val, ← zpow_natCast, ← zpow_mul, mul_comm m]
    rw [hm] at ha
    exact ha
  have hw := EvenAt.residue U W hle he b hbu
  simp only [b, map_prod, map_zpow, ht] at hw
  obtain ⟨c, hc⟩ := hw
  exact hx _ c hc

end Nyll.NeukirchUchida.Horizontal
