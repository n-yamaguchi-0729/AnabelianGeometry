/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Basic
import Mathlib.Tactic.Ring

/-!
# The exceptional coset of a rigid subgroup

A multiplicative map to an additive group gives a rigid kernel if every
sum of differently valued elements has one of the two original values.
All possible failures of preadditivity then occur in one coset of order
two. The argument works with any abelian target.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Rigid

variable {K V : Type*} [Field K] [AddCommGroup V] {f : K → V} {x y z : K}

/-- An additive character of the multiplicative group, trivial on signs
and extended by zero at zero. -/
structure IsLog (f : K → V) : Prop where
  /-- Convention at zero. -/
  zero : f 0 = 0
  /-- The character kills the sign. -/
  neg : ∀ x, f (-x) = f x
  /-- Multiplicative to additive homomorphism away from zero. -/
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y

/-- Rigidity of sums with distinct character values. -/
def RigidSum (f : K → V) : Prop :=
  ∀ ⦃x y : K⦄, x ≠ 0 → y ≠ 0 → f x ≠ f y → f (x + y) = f x ∨ f (x + y) = f y

theorem IsLog.one (h : IsLog f) : f 1 = 0 := by
  simpa using h.mul one_ne_zero one_ne_zero

theorem IsLog.inv (h : IsLog f) (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp only [hx, inv_zero, h.zero, neg_zero]
  · exact eq_neg_of_add_eq_zero_left (by
      rw [← h.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, h.one])

theorem IsLog.ne (h : IsLog f) (hx : f x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hx h.zero

theorem IsLog.shift_ne (h : IsLog f) (hx : f x ≠ 0) : 1 + x ≠ 0 := by
  intro e
  exact hx (by rw [eq_neg_of_add_eq_zero_right e, h.neg, h.one])

theorem RigidSum.sub (hr : RigidSum f) (h : IsLog f) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : f x ≠ f y) : f (x - y) = f x ∨ f (x - y) = f y := by
  simpa only [sub_eq_add_neg, h.neg] using
    hr hx (neg_ne_zero.mpr hy) (by rwa [h.neg])

private def Exceptional (f : K → V) (x : K) : Prop :=
  f x ≠ 0 ∧ f (1 + x) = 0 ∧ ∃ y, f y ≠ 0 ∧ f (1 + y) = 0 ∧ f (1 - x * y) ≠ 0

private theorem product_eq (h : IsLog f) (hr : RigidSum f)
    (hx : f x ≠ 0) (hx' : f (1 + x) = 0) (hy : f y ≠ 0) (hy' : f (1 + y) = 0)
    (hb : f (1 - x * y) ≠ 0) : f (1 - x * y) = f x := by
  have hc : f (x * (1 + y)) = f x := by rw [h.mul (h.ne hx) (h.shift_ne hy), hy', add_zero]
  have e := hr.sub h (h.shift_ne hx) (h.ne (hc.trans_ne hx)) (by rw [hx', hc]; exact hx.symm)
  rw [show 1 + x - x * (1 + y) = 1 - x * y by ring, hx', hc] at e
  exact e.resolve_left hb

private theorem product_pair (h : IsLog f) (hr : RigidSum f)
    (hx : f x ≠ 0) (hx' : f (1 + x) = 0) (hy : f y ≠ 0) (hy' : f (1 + y) = 0)
    (hb : f (1 - x * y) ≠ 0) : f x = f y := by
  rw [← product_eq h hr hx hx' hy hy' hb, mul_comm x y]
  exact product_eq h hr hy hy' hx hx' (by rwa [mul_comm y x])

private theorem exceptional_order (h : IsLog f) (hr : RigidSum f)
    (he : Exceptional f x) : f x + f x = 0 := by
  obtain ⟨hx, hx', y, hy, hy', hb⟩ := he
  have e := product_pair h hr hx hx' hy hy' hb
  have hm := h.mul (h.ne hx) (h.ne hy)
  rw [← e] at hm
  by_contra hn
  have hne : f (x * y) ≠ 0 := hm.trans_ne hn
  have ht := hr.sub h one_ne_zero (h.ne hne) (h.one.trans_ne hne.symm)
  rw [h.one, product_eq h hr hx hx' hy hy' hb, h.mul (h.ne hx) (h.ne hy)] at ht
  exact hy (by simpa using (ht.resolve_left hx).symm)

private theorem exceptional_dominates (h : IsLog f) (hr : RigidSum f) (he : Exceptional f x)
    (hz : f z ≠ 0) (hz' : f (1 + z) = 0) (hne : f z ≠ f x) :
    f (x - z) = f x := by
  have ht := exceptional_order h hr he
  obtain ⟨hx, hx', y, hy, hy', hb⟩ := he
  have e := product_pair h hr hx hx' hy hy' hb
  have hzy : f z + f y ≠ 0 := by
    intro heq
    apply hne
    exact add_right_cancel (heq.trans (by rw [← e, ht]))
  have hm : f (z * y) ≠ 0 := (h.mul (h.ne hz) (h.ne hy)).trans_ne hzy
  have hn : 1 - z * y ≠ 0 := sub_ne_zero.mpr (fun he' ↦ hm (he' ▸ h.one))
  have h₀ : f (1 - z * y) = 0 := by
    by_contra h'
    exact hne ((product_pair h hr hz hz' hy hy' h').trans e.symm)
  refine (hr.sub h (h.ne hx) (h.ne hz) hne.symm).resolve_right fun ht' ↦ ?_
  have hv : f ((x - z) * y) = f z + f y := by
    rw [h.mul (h.ne (ht'.trans_ne hz)) (h.ne hy), ht']
  have hc := hr.sub h hn (h.ne (hv.trans_ne hzy)) (h₀.trans_ne (hv.trans_ne hzy).symm)
  rw [show 1 - z * y - (x - z) * y = 1 - x * y by ring, h₀, hv,
    product_eq h hr hx hx' hy hy' hb, e] at hc
  exact hz (by simpa using (hc.resolve_left hy).symm)

/-- A single element of order at most two accounts for every obstruction
to preadditivity. -/
theorem RigidSum.exception (hr : RigidSum f) (h : IsLog f) :
    ∃ t : V, t + t = 0 ∧ ∀ x y, f x ≠ 0 → f (1 + x) = 0 →
      f y ≠ 0 → f (1 + y) = 0 → f (1 - x * y) ≠ 0 → f x = t := by
  by_cases hex : ∃ z, Exceptional f z
  · obtain ⟨z, hz⟩ := hex
    refine ⟨f z, exceptional_order h hr hz, fun x y hx hx' hy hy' hb ↦ ?_⟩
    have he : Exceptional f x := ⟨hx, hx', y, hy, hy', hb⟩
    by_contra hn
    apply hn
    rw [← exceptional_dominates h hr he hz.1 hz.2.1 (Ne.symm hn), ← h.neg (x - z), neg_sub,
      exceptional_dominates h hr hz hx hx' hn]
  · exact ⟨0, zero_add _, fun x y hx hx' hy hy' hb ↦
      False.elim (hex ⟨x, hx, hx', y, hy, hy', hb⟩)⟩

end Nyll.NeukirchUchida.Rigid
