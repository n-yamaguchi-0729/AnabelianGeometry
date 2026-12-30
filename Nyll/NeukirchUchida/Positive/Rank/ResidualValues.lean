/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.CoarseUnits
public import Nyll.NeukirchUchida.Horizontal.Limit
public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.ResidueValuationSubring

/-! # Value ranks of a refinement and its induced residue valuation -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing ValuationSubring
open Horizontal (ValueIndependent ValueBasis)

variable {K : Type*} [Field K] {T W : ValuationSubring K} {r e d : ℕ}

/-- The fine valuation ring is the inverse image, in the coarse
valuation ring, of the induced residue valuation ring. -/
theorem residual_membership (h : T ≤ W) (a : W) :
    (a : K) ∈ T ↔ residue W a ∈ T.residueValuationSubring W h := by
  rw [mem_residueValuationSubring_iff]
  refine ⟨fun ha ↦ ⟨⟨a, ha⟩, rfl⟩, ?_⟩
  rintro ⟨b, hb⟩
  have hz : residue W (a - T.inclusion W h b) = 0 := by rw [map_sub, hb, sub_self]
  have hn : (a : K) - b ∈ W.nonunits :=
    coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp hz)
  have hm := T.nonunits_subset (nonunits_le_nonunits.mpr h hn)
  have he := T.add_mem _ _ hm b.property
  rwa [sub_add_cancel] at he

private theorem unit_residue_test {R : ValuationSubring (ResidueField W)}
    (he : ∀ a : W, (a : K) ∈ T ↔ residue W a ∈ R) (u : W.unitGroup) :
    u.val ∈ T.unitGroup ↔ W.unitGroupToResidueFieldUnits u ∈ R.unitGroup := by
  rw [Horizontal.unit_at_iff, Horizontal.unit_at_iff]
  have hi (v : W.unitGroup) :
      (v.val : K) ∈ T ↔ (W.unitGroupToResidueFieldUnits v : ResidueField W) ∈ R :=
    he (W.unitGroupMulEquiv v)
  rw [hi u]
  have hv := hi u⁻¹
  simp only [map_inv, Subgroup.coe_inv, Units.val_inv_eq_inv_val] at hv
  exact and_congr_right fun _ ↦ hv

/-- A refinement with full value rank forces its induced valuation
on the residue field to account for the missing rank. -/
theorem residual_rank (h : T ≤ W) (b : ValueBasis T d) (c : ValueBasis W r) :
    ∃ e : ℕ, r + e = d ∧ ∃ y : Fin e → (ResidueField W)ˣ,
      ValueIndependent (T.residueValuationSubring W h) y := by
  obtain ⟨e, he, x, hx, hu⟩ := independent_coarse_units h b c
  let u (i : Fin e) : W.unitGroup := ⟨x i, hu i⟩
  refine ⟨e, he, fun i ↦ W.unitGroupToResidueFieldUnits (u i), fun m hm ↦ ?_⟩
  have h' := (unit_residue_test (residual_membership h) (∏ i, u i ^ m i)).mpr
    (by simp only [map_prod, map_zpow]; exact hm)
  apply hx
  simpa only [u, Subgroup.val_finsetProd, SubgroupClass.coe_zpow] using h'

/-- Independent values of the coarsening and of the residue
valuation combine to give independent values of the refinement. -/
theorem independent_refinement {R : ValuationSubring (ResidueField W)}
    (h : T ≤ W) (he : ∀ a : W, (a : K) ∈ T ↔ residue W a ∈ R)
    {x : Fin r → Kˣ} (hx : ValueIndependent W x)
    {y : Fin e → (ResidueField W)ˣ} (hy : ValueIndependent R y) :
    ∃ z : Fin (r + e) → Kˣ, ValueIndependent T z := by
  choose u hu using fun i ↦ W.surjective_unitGroupToResidueFieldUnits (y i)
  refine ⟨Fin.append x (fun i ↦ (u i).val), fun m hm ↦ ?_⟩
  rw [Fin.prod_univ_add] at hm
  simp only [Fin.append_left, Fin.append_right] at hm
  let v := ∏ i, u i ^ m (Fin.natAdd r i)
  have hv : v.val = ∏ i, (u i).val ^ m (Fin.natAdd r i) := by
    simp only [v, Subgroup.val_finsetProd, SubgroupClass.coe_zpow]
  rw [← hv] at hm
  have ht : ∀ i : Fin r, m (Fin.castAdd e i) = 0 :=
    hx _ ((W.unitGroup.mul_mem_cancel_right v.property).mp (unitGroup_le_unitGroup.mpr h hm))
  refine Fin.addCases ht ?_
  simp only [ht, zpow_zero, Finset.prod_const_one, one_mul] at hm
  have hr := (unit_residue_test he v).mp hm
  simp only [v, map_prod, map_zpow, hu] at hr
  exact hy _ hr

end Nyll.NeukirchUchida.Positive
