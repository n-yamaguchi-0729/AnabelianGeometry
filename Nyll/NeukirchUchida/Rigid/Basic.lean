/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Preadditive rigid subgroups

Work on the field itself, excluding zero from the multiplicative subgroup.
An element outside the subgroup is small when adding one sends it into
the subgroup. The preadditivity condition controls products of two small
elements, including when their product is in the subgroup.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Rigid

variable {K : Type*} [Field K] (H : Submonoid K)

/-- An element outside the subgroup whose sum with one is in the subgroup. -/
def Small (x : K) : Prop := x ≠ 0 ∧ x ∉ H ∧ 1 + x ∈ H

/-- The two classes of a sum when its summands represent distinct classes. -/
structure IsRigid : Prop where
  /-- The subgroup consists of nonzero elements. -/
  zero_notMem : (0 : K) ∉ H
  /-- Changing sign preserves the coset. -/
  neg_one : (-1 : K) ∈ H
  /-- The submonoid is closed under inversion. -/
  inv : ∀ {x : K}, x ∈ H → x⁻¹ ∈ H
  /-- Either the element or its inverse is small. -/
  dichotomy : ∀ x : K, x ≠ 0 → x ∉ H → 1 + x ∈ H ∨ 1 + x⁻¹ ∈ H

/-- The extra product condition used to construct the valuation. -/
structure Preadditive : Prop extends IsRigid H where
  /-- Products of small elements have the same complement class as zero. -/
  sub_mul : ∀ {x y}, Small H x → Small H y → 1 - x * y ∈ H

/-- Multipliers in the subgroup preserving the small elements. -/
def Stable (a : K) : Prop := a ∈ H ∧ ∀ x : K, Small H x → Small H (a * x)

variable {H} {x y a b : K}

theorem IsRigid.ne (h : IsRigid H) (hx : x ∈ H) : x ≠ 0 :=
  fun e ↦ h.zero_notMem (e ▸ hx)

theorem IsRigid.neg (h : IsRigid H) (hx : x ∈ H) : -x ∈ H := by
  simpa using H.mul_mem h.neg_one hx

theorem IsRigid.notMem_mul (h : IsRigid H) (ha : a ∈ H) (hx : x ∉ H) : a * x ∉ H := by
  intro e
  exact hx (by simpa only [inv_mul_cancel_left₀ (h.ne ha)] using H.mul_mem (h.inv ha) e)

theorem IsRigid.small_or_inv (h : IsRigid H) (hx : x ≠ 0) (hx' : x ∉ H) :
    Small H x ∨ Small H x⁻¹ := by
  rcases h.dichotomy x hx hx' with e | e
  · exact Or.inl ⟨hx, hx', e⟩
  · exact Or.inr ⟨inv_ne_zero hx, fun he ↦ hx' (by simpa using h.inv he), e⟩

theorem Small.not_inv (hx : Small H x) (h : IsRigid H) : ¬Small H x⁻¹ := by
  intro hi
  have e : x * (1 + x⁻¹) = 1 + x := by rw [mul_add, mul_one, mul_inv_cancel₀ hx.1, add_comm]
  exact h.notMem_mul hi.2.2 hx.2.1 (by rw [mul_comm, e]; exact hx.2.2)

theorem Small.neg (hx : Small H x) (h : Preadditive H) : Small H (-x) := by
  have he : (1 + x) * (1 + -x) = 1 - x * x := by ring
  refine ⟨neg_ne_zero.mpr hx.1, fun e ↦ hx.2.1 (by simpa using h.neg e), ?_⟩
  have e := h.sub_mul hx hx
  rw [← he] at e
  simpa only [inv_mul_cancel_left₀ (h.ne hx.2.2)] using H.mul_mem (h.inv hx.2.2) e

private theorem inv_shift_eq (hx : Small H x) (h : IsRigid H) :
    1 + -(1 + x)⁻¹ * x = (1 + x)⁻¹ := by
    rw [← mul_right_inj' (h.ne hx.2.2), mul_inv_cancel₀ (h.ne hx.2.2), mul_add,
      ← mul_assoc, mul_neg, mul_inv_cancel₀ (h.ne hx.2.2)]
    ring

theorem Small.inv_shift (hx : Small H x) (h : IsRigid H) :
    Small H (-(1 + x)⁻¹ * x) := by
  have h₁ := h.neg (h.inv hx.2.2)
  refine ⟨mul_ne_zero (h.ne h₁) hx.1, h.notMem_mul h₁ hx.2.1, ?_⟩
  rw [inv_shift_eq hx h]
  exact h.inv hx.2.2

theorem Stable.mul (ha : Stable H a) (hb : Stable H b) : Stable H (a * b) :=
  ⟨H.mul_mem ha.1 hb.1, fun z hz ↦ by rw [mul_assoc]; exact ha.2 _ (hb.2 _ hz)⟩

theorem Small.one_add (hx : Small H x) (h : Preadditive H) : Stable H (1 + x) := by
  refine ⟨hx.2.2, fun y hy ↦ ⟨mul_ne_zero (h.ne hx.2.2) hy.1, h.notMem_mul hx.2.2 hy.2.1, ?_⟩⟩
  have e := H.mul_mem hy.2.2 (h.sub_mul (hy.inv_shift h.toIsRigid) hx)
  rw [mul_sub, mul_one, ← mul_assoc, ← mul_assoc, mul_neg, mul_inv_cancel₀ (h.ne hy.2.2)] at e
  convert e using 1
  ring

theorem Small.one_add_inv (hx : Small H x) (h : Preadditive H) : Stable H (1 + x)⁻¹ := by
  rw [← inv_shift_eq hx h.toIsRigid]
  exact (hx.inv_shift h.toIsRigid).one_add h

/-- A factorization preserving membership in any smaller subgroup containing
the shifts of small elements. -/
theorem Small.factor_mul (hx : Small H x) (hy : Small H y) (h : Preadditive H) :
    ∃ z, Small H z ∧ 1 + x * y = (1 + x) * (1 + z) := by
  refine ⟨_, ((hy.neg h).one_add h).2 _ (hx.inv_shift h.toIsRigid), ?_⟩
  rw [mul_add, mul_one, mul_left_comm, ← mul_assoc (1 + x), mul_neg,
    mul_inv_cancel₀ (h.ne hx.2.2)]
  ring

theorem Small.one_add_mul (hx : Small H x) (hy : Small H y) (h : Preadditive H) :
    Stable H (1 + x * y) ∧ Stable H (1 + x * y)⁻¹ := by
  obtain ⟨z, hz, he⟩ := hx.factor_mul hy h
  rw [he, mul_inv]
  exact ⟨(hx.one_add h).mul (hz.one_add h), (hx.one_add_inv h).mul (hz.one_add_inv h)⟩

end Nyll.NeukirchUchida.Rigid
