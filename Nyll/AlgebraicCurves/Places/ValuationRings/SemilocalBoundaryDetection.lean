/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.SemilocalUnits
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqFinset
public import Mathlib.Data.Finset.Card

/-!
# Detecting the original finite boundary from semilocal units

The existing weak approximation theorem realizes order zero at every original
boundary place and any prescribed order at an exterior place. Thus the finite
boundary is exactly the set of places vanishing on the original unit group.
An order-preserving equivalence of these groups consequently preserves the
boundary itself; this is a conclusion, not a new hypothesis.
-/

@[expose] public section

namespace AlgebraicCurve

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]

/-- Existing weak approximation gives an actual semilocal unit with any
specified integer order at a place outside the original finite boundary. -/
theorem exists_semilocalUnit_ord_eq_of_not_mem
    (S : Finset (Place K F)) (Q : Place K F) (hQ : Q ∉ S) (n : ℤ) :
    ∃ u : semilocalUnits (S : Set (Place K F)), Q.ord (u.val : F) = n := by
  classical
  obtain ⟨f, hf0, hf⟩ := Place.exists_forall_ord_eq_finset (insert Q S)
    (fun P => if P = Q then n else 0)
  have hboundary : Units.mk0 f hf0 ∈ semilocalUnits (S : Set (Place K F)) := by
    intro P hP
    have hPQ : P ≠ Q := fun h => hQ (h ▸ hP)
    exact (hf P (Finset.mem_insert_of_mem hP)).trans (ite_eq_right hPQ)
  let u : semilocalUnits (S : Set (Place K F)) := ⟨Units.mk0 f hf0, hboundary⟩
  have hu : (u.val : F) = f := rfl
  refine ⟨u, ?_⟩
  rw [hu]
  exact (hf Q (Finset.mem_insert_self _ _)).trans (ite_eq_left rfl)

/-- The actual unit group detects precisely the original finite boundary. -/
theorem mem_boundary_iff_forall_semilocalUnit_ord_eq_zero
    (S : Finset (Place K F)) (P : Place K F) :
    P ∈ S ↔ ∀ u : semilocalUnits (S : Set (Place K F)), P.ord (u.val : F) = 0 := by
  constructor
  · exact fun hP u => u.property P hP
  · intro h
    by_contra hP
    obtain ⟨u, hu⟩ := exists_semilocalUnit_ord_eq_of_not_mem S P hP 1
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (hu.symm.trans (h u))

/-- The same original order comparison, written for the inverse maps. -/
theorem semilocalUnits_order_symm
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂) (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (Q : Place K₂ F₂) (u : semilocalUnits S₂) :
    (v.symm Q).ord ((e.symm u).val : F) = Q.ord (u.val : F₂) := by
  simpa only [Equiv.apply_symm_apply, MulEquiv.apply_symm_apply] using
    (hord (v.symm Q) (e.symm u)).symm

/-- Original all-place orders and the unit-group equivalence force the
original boundary correspondence. -/
theorem mem_boundary_iff_mem_of_semilocalUnits_order
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F)) (P : Place K F) :
    P ∈ S ↔ v P ∈ S₂ := by
  rw [mem_boundary_iff_forall_semilocalUnit_ord_eq_zero,
    mem_boundary_iff_forall_semilocalUnit_ord_eq_zero]
  constructor
  · intro h u
    have hcompare := hord P (e.symm u)
    rw [e.apply_symm_apply] at hcompare
    exact hcompare.trans (h (e.symm u))
  · intro h u
    exact (hord P u).symm.trans (h (e u))

/-- The cardinality of the original boundary is recovered from the same data. -/
theorem boundary_card_eq_of_semilocalUnits_order
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F)) :
    S.card = S₂.card := by
  apply Finset.card_bij (fun P _ => v P)
  · intro P hP
    exact (mem_boundary_iff_mem_of_semilocalUnits_order S S₂ e v hord P).mp hP
  · intro P _ Q _ hPQ
    exact v.injective hPQ
  · intro Q hQ
    refine ⟨v.symm Q, ?_, v.apply_symm_apply Q⟩
    apply (mem_boundary_iff_mem_of_semilocalUnits_order S S₂ e v hord (v.symm Q)).mpr
    simpa only [Equiv.apply_symm_apply] using hQ

end AlgebraicCurve
