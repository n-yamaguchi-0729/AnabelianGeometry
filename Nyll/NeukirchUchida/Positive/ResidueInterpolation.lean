/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Reconstruction of the field laws from residue values -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing ValuationSubring

variable {A B : Type*} [Field A] [Field B]

private theorem residue_separates (U : ValuationSubring A) {x y : A}
    (hx : x ∈ U) (hy : y ∈ U) (hz : (x - y)⁻¹ ∈ U)
    (he : residue U ⟨x, hx⟩ = residue U ⟨y, hy⟩) : x = y := by
  have h : residue U (⟨x, hx⟩ - ⟨y, hy⟩) = 0 := by rw [map_sub, he, sub_self]
  have hn : x - y ∈ U.nonunits :=
    coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp h)
  exact sub_eq_zero.mp ((U.mem_nonunits_iff_or.mp hn).resolve_right (not_not.mpr hz))

variable {ι : Type*} (U : ι → ValuationSubring A) (W : ι → ValuationSubring B)
    (r : ∀ i, W i →+* ResidueField (U i))
    (ha : ∀ s : Set A, s.Finite → ∃ i, s ⊆ U i)

include ha in
/-- Independent choices of lifts of the residue data preserve all
field operations. Only the places at which the chosen lift is regular
are tested. No multiplicative compatibility is assumed. -/
theorem ringHom_of_residue_lifts (f : B → A)
    (h : ∀ b i, ∀ hb : f b ∈ U i, ∃ h' : b ∈ W i,
      r i ⟨b, h'⟩ = residue (U i) ⟨f b, hb⟩) :
    ∃ e : B →+* A, ∀ b, e b = f b := by
  have test (x y z w : A) :
      ∃ i, x ∈ U i ∧ y ∈ U i ∧ z ∈ U i ∧ w ∈ U i := by
    obtain ⟨i, hi⟩ := ha _ ((((Set.finite_singleton w).insert z).insert y).insert x)
    exact ⟨i, hi (Or.inl rfl), hi (Or.inr (Or.inl rfl)), hi (Or.inr (Or.inr (Or.inl rfl))),
      hi (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hadd (x y : B) : f (x + y) = f x + f y := by
    obtain ⟨i, a, b, c, d⟩ := test (f x) (f y) (f (x + y)) (f (x + y) - (f x + f y))⁻¹
    obtain ⟨u, hu⟩ := h x i a
    obtain ⟨v, hv⟩ := h y i b
    obtain ⟨_, hw⟩ := h (x + y) i c
    apply residue_separates (U i) c ((U i).add_mem _ _ a b) d
    exact hw.symm.trans ((map_add (r i) ⟨x, u⟩ ⟨y, v⟩).trans
      ((congrArg₂ (· + ·) hu hv).trans (map_add (residue (U i)) ⟨f x, a⟩ ⟨f y, b⟩).symm))
  have hmul (x y : B) : f (x * y) = f x * f y := by
    obtain ⟨i, a, b, c, d⟩ := test (f x) (f y) (f (x * y)) (f (x * y) - (f x * f y))⁻¹
    obtain ⟨u, hu⟩ := h x i a
    obtain ⟨v, hv⟩ := h y i b
    obtain ⟨_, hw⟩ := h (x * y) i c
    apply residue_separates (U i) c ((U i).mul_mem _ _ a b) d
    exact hw.symm.trans ((map_mul (r i) ⟨x, u⟩ ⟨y, v⟩).trans
      ((congrArg₂ (· * ·) hu hv).trans (map_mul (residue (U i)) ⟨f x, a⟩ ⟨f y, b⟩).symm))
  have h1 : f 1 = 1 := by
    obtain ⟨i, a, b, _, d⟩ := test (f 1) 1 0 (f 1 - 1)⁻¹
    obtain ⟨_, hw⟩ := h 1 i a
    exact residue_separates (U i) a b d (hw.symm.trans
      ((map_one (r i)).trans (map_one (residue (U i))).symm))
  have h0 : f 0 = 0 := add_left_cancel
    ((hadd 0 0).symm.trans ((congrArg f (add_zero 0)).trans (add_zero _).symm))
  let e : B →+* A :=
    { toFun := f
      map_zero' := h0
      map_one' := h1
      map_add' := hadd
      map_mul' := hmul }
  exact ⟨e, fun _ ↦ rfl⟩

end Nyll.NeukirchUchida.Positive
