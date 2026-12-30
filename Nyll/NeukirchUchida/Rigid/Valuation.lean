/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Multiplication
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# A valuation from a preadditive rigid subgroup

The candidate ring is closed under addition since two nonunits cannot
sum to one. Its unit group lies in the prescribed subgroup. Its principal
units belong to any subgroup containing the translates of small elements.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Rigid

variable {K : Type*} [Field K] {H T : Submonoid K} {x y z : K}

private theorem inv_mul_not_admissible (h : Preadditive H) (hx : Admissible H x)
    (hx' : x ≠ 0) (hz : ¬Admissible H z) : ¬Admissible H (x * z⁻¹)⁻¹ := by
  intro he
  have ha := hx.mul he h
  rw [mul_inv, inv_inv, mul_inv_cancel_left₀ hx'] at ha
  exact hz ha

theorem Admissible.add (hx : Admissible H x) (hy : Admissible H y) (h : Preadditive H) :
    Admissible H (x + y) := by
  by_cases hx' : x = 0
  · simpa [hx'] using hy
  by_cases hy' : y = 0
  · simpa [hy'] using hx
  by_contra hz
  have hne : x + y ≠ 0 := fun e ↦ hz (Or.inl e)
  have hn : ¬Admissible H (-(x * (x + y)⁻¹))⁻¹ := by
    rw [inv_neg]
    intro he
    exact inv_mul_not_admissible h hx hx' hz (by simpa using he.neg h)
  have hm := ((hx.mul ((h.total _).resolve_left hz) h).neg h).one_add_inv h hn
  have he : 1 + -(x * (x + y)⁻¹) = y * (x + y)⁻¹ := by
    rw [← mul_inv_cancel₀ hne, add_mul, add_right_comm, add_neg_cancel, zero_add]
  rw [he] at hm
  exact inv_mul_not_admissible h hy hy' hz hm

/-- The rigid valuation ring of a preadditive subgroup. -/
def Preadditive.valuation (h : Preadditive H) : ValuationSubring K where
  carrier := {x | Admissible H x}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr (Or.inr ⟨H.one_mem, fun _ hx ↦ by rw [one_mul]; exact hx⟩)
  add_mem' := fun hx hy ↦ Admissible.add hx hy h
  neg_mem' := fun hx ↦ Admissible.neg hx h
  mul_mem' := fun hx hy ↦ Admissible.mul hx hy h
  mem_or_inv_mem' := h.total

theorem Preadditive.units (h : Preadditive H) (u : Kˣ) (hu : u ∈ h.valuation.unitGroup) :
    (u : K) ∈ H := by
  have hm : Admissible H (u : K) :=
    (h.valuation.valuation_le_one_iff _).mp ((h.valuation.mem_unitGroup_iff u).mp hu).le
  have hi : Admissible H ((u⁻¹ : Kˣ) : K) :=
    (h.valuation.valuation_le_one_iff _).mp ((h.valuation.mem_unitGroup_iff u⁻¹).mp
      (h.valuation.unitGroup.inv_mem hu)).le
  rw [Units.val_inv_eq_inv_val] at hi
  rcases hm with he | hs | ht
  · exact False.elim (u.ne_zero he)
  · rcases hi with he | hs' | ht
    · exact False.elim (inv_ne_zero u.ne_zero he)
    · exact False.elim (hs.not_inv h.toIsRigid hs')
    · simpa using h.inv ht.1
  · exact ht.1

/-- Principal units lie in any smaller multiplicative subgroup containing
the shifts of small elements. -/
theorem Preadditive.principal_units (h : Preadditive H)
    (ht : ∀ x, Small H x → 1 + x ∈ T) (u : Kˣ) (hu : u ∈ h.valuation.principalUnitGroup) :
    (u : K) ∈ T := by
  have hn : (u : K) - 1 ∈ h.valuation.nonunits :=
    (h.valuation.mem_nonunits_iff).mpr hu
  have hx : Admissible H ((u : K) - 1) := ValuationSubring.nonunits_subset hn
  rcases h.valuation.mem_nonunits_iff_or.mp hn with he | hi
  · rw [sub_eq_zero.mp he]
    exact T.one_mem
  have hs : 1 + ((u : K) - 1) ∈ T := by
    rcases hx.factor h hi with h' | ⟨a, b, ha, hb, he⟩
    · exact ht _ h'
    · obtain ⟨z, hz, hmul⟩ := ha.factor_mul hb h
      rw [he, hmul]
      exact T.mul_mem (ht _ ha) (ht _ hz)
  simpa using hs

theorem Preadditive.ne_top (h : Preadditive H) {x : K} (hx : x ≠ 0) (hx' : x ∉ H) :
    h.valuation ≠ ⊤ := by
  intro he
  have hd (y : K) : Admissible H y := show y ∈ h.valuation from by rw [he]; trivial
  have hs (y : K) (hy : y ≠ 0) (ht : y ∉ H) : Small H y :=
    ((hd y).resolve_left hy).resolve_right (fun e ↦ ht e.1)
  exact (hs x hx hx').not_inv h.toIsRigid
    (hs _ (inv_ne_zero hx) (fun e ↦ hx' (by simpa using h.inv e)))

end Nyll.NeukirchUchida.Rigid
