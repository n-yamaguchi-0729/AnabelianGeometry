/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Refinement
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.CharP.Algebra

/-! # Limits of valuation rings and persistence of orders -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing ValuationSubring

variable {ι L : Type*} [Field L]

/-- The valuation ring given by integrality almost everywhere. -/
def limitRing (u : Ultrafilter ι) (V : ι → ValuationSubring L) : ValuationSubring L where
  carrier := {x | ∀ᶠ i in u, x ∈ V i}
  zero_mem' := Eventually.of_forall fun i ↦ (V i).zero_mem
  one_mem' := Eventually.of_forall fun i ↦ (V i).one_mem
  add_mem' := fun hx hy ↦ (Eventually.and hx hy).mono fun i h ↦ (V i).add_mem _ _ h.1 h.2
  mul_mem' := fun hx hy ↦ (Eventually.and hx hy).mono fun i h ↦ (V i).mul_mem _ _ h.1 h.2
  neg_mem' := fun hx ↦ Eventually.mono hx fun i h ↦ (V i).neg_mem _ h
  mem_or_inv_mem' := fun x ↦ Ultrafilter.eventually_or.mp
    (Eventually.of_forall fun i ↦ (V i).mem_or_inv_mem x)

variable {u : Ultrafilter ι} {V : ι → ValuationSubring L}

theorem limit_not_mem {x : L} (h : x ∉ limitRing u V) : ∀ᶠ i in u, x ∉ V i :=
  Ultrafilter.eventually_not.mpr h

/-- A limit of places of residue characteristic zero again has residue
characteristic zero. -/
theorem limit_charZero [CharZero L] (u : Ultrafilter ι) (V : ι → ValuationSubring L)
    [∀ i, CharZero (ResidueField (V i))] : CharZero (ResidueField (limitRing u V)) := by
  let W := limitRing u V
  have hi (q : ℚ) : algebraMap ℚ L q ∈ W := Eventually.of_forall fun i ↦ by
    have := isTrivialOn_rat (V i)
    exact ((V i).valuation_le_one_iff _).mp
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ q)
  exact charZero_of_injective_ringHom
    ((residue W).comp ((algebraMap ℚ L).codRestrict W hi)).injective

theorem unit_at_iff {W : ValuationSubring L} {x : Lˣ} :
    x ∈ W.unitGroup ↔ (x : L) ∈ W ∧ (x : L)⁻¹ ∈ W := by
  rw [mem_unitGroup_iff, le_antisymm_iff, W.valuation_le_one_iff,
    W.valuation.one_le_val_iff x.ne_zero, W.valuation_le_one_iff]

theorem limit_unit {x : Lˣ} (h : x ∈ (limitRing u V).unitGroup) :
    ∀ᶠ i in u, x ∈ (V i).unitGroup := by
  obtain ⟨ha, hb⟩ := unit_at_iff.mp h
  exact (Eventually.and (show ∀ᶠ i in u, (x : L) ∈ V i from ha) hb).mono fun _ h ↦
    unit_at_iff.mpr h

theorem limit_nonunit {x : L} (h : x ∈ (limitRing u V).nonunits) :
    ∀ᶠ i in u, x ∈ (V i).nonunits := by
  by_cases hx : x = 0
  · subst x
    exact Eventually.of_forall fun i ↦
      (V i).mem_nonunits_iff.mpr (by rw [map_zero]; exact zero_lt_one)
  have h' : x⁻¹ ∉ limitRing u V := by
    rw [← valuation_le_one_iff, ← Valuation.one_le_val_iff _ hx]
    exact (mem_nonunits_iff _ |>.mp h).not_ge
  filter_upwards [limit_not_mem h'] with i hi
  rwa [(V i).mem_nonunits_iff, ← not_le, (V i).valuation.one_le_val_iff hx,
    (V i).valuation_le_one_iff]

theorem limit_comap {F : Type*} [Field F] (u : Ultrafilter ι) (V : ι → ValuationSubring L)
    (f : F →+* L) :
    (limitRing u V).comap f = limitRing u (fun i ↦ (V i).comap f) := rfl

end Nyll.NeukirchUchida.Horizontal
