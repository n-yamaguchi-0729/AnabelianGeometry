/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Basic

/-!
# The multiplicative part of the rigid valuation

An element and its inverse cannot both be small. More strongly, no four
small elements multiply to one. This gives closure under multiplication
and shows that every nonunit, up to sign, is a product of at most two
small elements.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Rigid

variable {K : Type*} [Field K] {H : Submonoid K} {x y z : K}

/-- The candidate valuation ring defined by the rigid subgroup. -/
def Admissible (H : Submonoid K) (x : K) : Prop :=
  x = 0 ∨ Small H x ∨ Stable H x

theorem Small.stable_mul (hx : Small H x) (hy : Small H y) (h : Preadditive H)
    (he : x * y ∈ H) : Stable H (x * y) := by
  refine ⟨he, fun z hz ↦ ?_⟩
  rcases h.small_or_inv (mul_ne_zero (h.ne he) hz.1)
    (h.notMem_mul he hz.2.1) with hs | hs
  · exact hs
  have hv := (hz.one_add_mul hs h).2
  rw [mul_inv, mul_comm (x * y)⁻¹, mul_inv_cancel_left₀ hz.1] at hv
  have ha := (hx.one_add_mul hy h).1.mul hv
  have e : (x * y) * (1 + (x * y)⁻¹) = 1 + x * y := by
    rw [mul_add, mul_one, mul_inv_cancel₀ (h.ne he), add_comm]
  rw [← e, mul_inv_cancel_right₀ (mt inv_eq_zero.mpr (h.ne hv.1))] at ha
  exact ha.2 _ hz

theorem Small.mul (hx : Small H x) (hy : Small H y) (h : Preadditive H) :
    Admissible H (x * y) := by
  by_cases he : x * y ∈ H
  · exact Or.inr (Or.inr (hx.stable_mul hy h he))
  · exact Or.inr (Or.inl ⟨mul_ne_zero hx.1 hy.1, he, (hx.one_add_mul hy h).1.1⟩)

theorem Admissible.mul (hx : Admissible H x) (hy : Admissible H y) (h : Preadditive H) :
    Admissible H (x * y) := by
  rcases hx with rfl | hx | hx
  · exact Or.inl (zero_mul _)
  · rcases hy with rfl | hy | hy
    · exact Or.inl (mul_zero _)
    · exact hx.mul hy h
    · rw [mul_comm]
      exact Or.inr (Or.inl (hy.2 _ hx))
  · rcases hy with rfl | hy | hy
    · exact Or.inl (mul_zero _)
    · exact Or.inr (Or.inl (hx.2 _ hy))
    · exact Or.inr (Or.inr (hx.mul hy))

theorem Admissible.neg (hx : Admissible H x) (h : Preadditive H) : Admissible H (-x) := by
  have hneg : Stable H (-1) :=
    ⟨h.neg_one, fun _ hy ↦ by rw [neg_one_mul]; exact hy.neg h⟩
  rw [← neg_one_mul]
  exact Admissible.mul (Or.inr (Or.inr hneg)) hx h

theorem IsRigid.factor_inv (h : IsRigid H) (hx : x ∈ H) (hs : ¬ Stable H x) :
    ∃ a b, Small H a ∧ Small H b ∧ x⁻¹ = a * b := by
  obtain ⟨a, ha, hn⟩ : ∃ a, Small H a ∧ ¬ Small H (x * a) := by
    by_contra! e
    exact hs ⟨hx, e⟩
  have hb := (h.small_or_inv (mul_ne_zero (h.ne hx) ha.1) (h.notMem_mul hx ha.2.1)).resolve_left hn
  exact ⟨a, _, ha, hb, by rw [mul_inv, mul_comm x⁻¹, mul_inv_cancel_left₀ ha.1]⟩

theorem Preadditive.total (h : Preadditive H) (x : K) :
    Admissible H x ∨ Admissible H x⁻¹ := by
  by_cases hx : x = 0
  · exact Or.inl (Or.inl hx)
  by_cases ht : x ∈ H
  · by_cases hs : Stable H x
    · exact Or.inl (Or.inr (Or.inr hs))
    obtain ⟨a, b, ha, hb, he⟩ := h.factor_inv ht hs
    exact Or.inr (by rw [he]; exact ha.mul hb h)
  · exact (h.small_or_inv hx ht).imp (fun e ↦ Or.inr (Or.inl e)) (fun e ↦ Or.inr (Or.inl e))

theorem Admissible.factor (hx : Admissible H x) (h : Preadditive H) (hn : ¬Admissible H x⁻¹) :
    Small H x ∨ ∃ a b, Small H a ∧ Small H b ∧ x = a * b := by
  rcases hx with rfl | hx | hx
  · exact False.elim (hn (Or.inl inv_zero))
  · exact Or.inl hx
  · right
    simpa using h.factor_inv (h.inv hx.1) (fun e ↦ hn (Or.inr (Or.inr e)))

theorem Admissible.one_add_inv (hx : Admissible H x) (h : Preadditive H)
    (hn : ¬ Admissible H x⁻¹) : Admissible H (1 + x)⁻¹ := by
  rcases hx.factor h hn with hs | ⟨a, b, ha, hb, rfl⟩
  · exact Or.inr (Or.inr (hs.one_add_inv h))
  · exact Or.inr (Or.inr (ha.one_add_mul hb h).2)

end Nyll.NeukirchUchida.Rigid
