/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Exception
public import Nyll.NeukirchUchida.Rigid.Valuation

/-!
# The rigid-element criterion

The subgroup outside which sums are rigid has a valuation whose principal
units are in the subgroup and whose units differ from it by at most one
coset of order two. This includes the exceptional case at the prime two.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Rigid

variable {K V : Type*} [Field K] [AddCommGroup V] {f : K → V} {x : K} {t : V}

/-- The inverse image in the multiplicative group of `{0, t}`. -/
def IsLog.enlarged (h : IsLog f) (ht : t + t = 0) : Submonoid K where
  carrier := {x | x ≠ 0 ∧ (f x = 0 ∨ f x = t)}
  one_mem' := ⟨one_ne_zero, Or.inl h.one⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨mul_ne_zero hx hy, ?_⟩
    rw [h.mul hx hy]
    rcases hx' with h₁ | h₁ <;> rcases hy' with h₂ | h₂ <;> simp only [h₁, h₂, add_zero,
      true_or, zero_add, or_true, ht]

theorem IsLog.isRigid (h : IsLog f) (hr : RigidSum f) (ht : t + t = 0) :
    IsRigid (h.enlarged ht) where
  zero_notMem e := e.1 rfl
  neg_one := ⟨neg_ne_zero.mpr one_ne_zero, Or.inl ((h.neg 1).trans h.one)⟩
  inv := by
    rintro x ⟨hx, he⟩
    refine ⟨inv_ne_zero hx, ?_⟩
    rw [h.inv]
    rcases he with e | e
    · exact Or.inl (by rw [e, neg_zero])
    · exact Or.inr (by rw [e]; exact (eq_neg_of_add_eq_zero_left ht).symm)
  dichotomy := by
    intro x hx hx'
    have hc : f x ≠ 0 := fun e ↦ hx' ⟨hx, Or.inl e⟩
    have hs := h.shift_ne hc
    rcases hr one_ne_zero hx (h.one.trans_ne hc.symm) with e | e
    · exact Or.inl ⟨hs, Or.inl (e.trans h.one)⟩
    right
    rw [show 1 + x⁻¹ = (1 + x) * x⁻¹ by rw [add_mul, one_mul, mul_inv_cancel₀ hx, add_comm]]
    exact ⟨mul_ne_zero hs (inv_ne_zero hx), Or.inl
      (by rw [h.mul hs (inv_ne_zero hx), h.inv, e, add_neg_cancel])⟩

private theorem shift (h : IsLog f) (hr : RigidSum f) (ht : t + t = 0)
    (hx : Small (h.enlarged ht) x) : f x ≠ 0 ∧ f (1 + x) = 0 := by
  have hn : f x ≠ 0 := fun e ↦ hx.2.1 ⟨hx.1, Or.inl e⟩
  refine ⟨hn, ?_⟩
  rcases hr one_ne_zero hx.1 (h.one.trans_ne hn.symm) with e | e
  · exact e.trans h.one
  · exact False.elim (hx.2.1 ⟨hx.1, e ▸ hx.2.2.2⟩)

/-- Rigidity gives a valuation whose principal units map to zero and whose
units have image of order at most two. -/
theorem RigidSum.valuation (hr : RigidSum f) (h : IsLog f) :
    ∃ (O : ValuationSubring K) (t : V), t + t = 0 ∧
      (∀ x ∈ O.unitGroup, f (x : K) = 0 ∨ f (x : K) = t) ∧
      (∀ x ∈ O.principalUnitGroup, f (x : K) = 0) := by
  obtain ⟨t, ht, he⟩ := hr.exception h
  have hp : Preadditive (h.enlarged ht) := by
    refine ⟨h.isRigid hr ht, fun {x y} hx hy ↦ ?_⟩
    obtain ⟨ha, hb⟩ := shift h hr ht hx
    obtain ⟨hc, hd⟩ := shift h hr ht hy
    have hxy : x * y ≠ 1 := by
      intro e
      have ey : y = x⁻¹ := by rw [← mul_right_inj' hx.1, e, mul_inv_cancel₀ hx.1]
      exact hx.not_inv (h.isRigid hr ht) (ey ▸ hy)
    refine ⟨sub_ne_zero.mpr hxy.symm, Or.inl ?_⟩
    by_contra hbad
    exact hx.2.1 ⟨hx.1, Or.inr (he x y ha hb hc hd hbad)⟩
  refine ⟨hp.valuation, t, ht, fun u hu ↦ (hp.units u hu).2, fun u hu ↦ ?_⟩
  have h' := hp.principal_units (T := h.enlarged (zero_add 0)) (fun x hx ↦
    ⟨hx.2.2.1, Or.inl (shift h hr ht hx).2⟩) u hu
  exact h'.2.elim id id

/-- Two distinct nonzero images guarantee a nontrivial valuation. -/
theorem RigidSum.nontrivial_valuation (hr : RigidSum f) (h : IsLog f)
    {x y : K} (hx : f x ≠ 0) (hy : f y ≠ 0) (he : f x ≠ f y) :
    ∃ (O : ValuationSubring K) (t : V), O ≠ ⊤ ∧ t + t = 0 ∧
      (∀ x ∈ O.unitGroup, f (x : K) = 0 ∨ f (x : K) = t) ∧
      (∀ x ∈ O.principalUnitGroup, f (x : K) = 0) := by
  obtain ⟨O, t, ht, hu, hp⟩ := hr.valuation h
  refine ⟨O, t, ?_, ht, hu, hp⟩
  intro ho
  have hall : O.unitGroup = ⊤ := by
    apply eq_top_iff.mpr
    intro a _
    let v : Oˣ := ⟨⟨a, by rw [ho]; trivial⟩, ⟨↑a⁻¹, by rw [ho]; trivial⟩,
      Subtype.ext a.val_inv, Subtype.ext a.inv_val⟩
    exact (O.unitGroupMulEquiv.symm v).property
  have hc (z : K) (hz : f z ≠ 0) : f z = t :=
    (hu (Units.mk0 z (h.ne hz)) (by rw [hall]; trivial)).resolve_left hz
  exact he ((hc x hx).trans (hc y hy).symm)

end Nyll.NeukirchUchida.Rigid
