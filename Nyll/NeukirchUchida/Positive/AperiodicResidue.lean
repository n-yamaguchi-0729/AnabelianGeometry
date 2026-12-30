/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ResidueUnits
public import Nyll.NeukirchUchida.Positive.Aperiodic
public import Nyll.NeukirchUchida.Positive.Tame.PrincipalUnit
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod

/-! # Functions with nonrepeating Frobenius powers in the residue field -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Polynomial IsLocalRing

variable {A B : Type*} [Field A] [Field B] {p : ℕ} {x y : B}

/-- A field embedding preserves nonrepetition of Frobenius powers. -/
theorem Aperiodic.map_embedding (hx : Aperiodic p x) (i : B →+* A) :
    Aperiodic p (i x) := by
  intro a b h
  apply hx
  apply i.injective
  rw [map_pow, map_pow]
  exact h

theorem Aperiodic.inv (hx : Aperiodic p x) : Aperiodic p x⁻¹ := by
  intro a b h
  change x⁻¹ ^ p ^ a = x⁻¹ ^ p ^ b at h
  rw [inv_pow, inv_pow] at h
  exact hx (inv_injective h)

variable [hp : Fact p.Prime]

/-- Over a finite field, failure of aperiodicity is equivalent to
algebraicity. No finiteness condition on the ambient field is needed. -/
theorem not_aperiodic_iff (k : Type*) [Field k] [Finite k] [Algebra k B] :
    ¬ Aperiodic p x ↔ IsAlgebraic k x := by
  refine ⟨fun h ↦ ?_, fun h hx ↦ hx.transcendental k h⟩
  unfold Aperiodic Function.Injective at h
  push Not at h
  obtain ⟨i, j, e, hij⟩ := h
  refine ⟨X ^ p ^ i - X ^ p ^ j, ?_, ?_⟩
  · intro h
    apply hij
    apply Nat.pow_right_injective hp.out.two_le
    simpa only [natDegree_X_pow] using congrArg natDegree (sub_eq_zero.mp h)
  rw [map_sub, map_pow, map_pow, aeval_X, e, sub_self]

theorem Aperiodic.add_of_not [CharP B p] (hx : Aperiodic p x) (hy : ¬ Aperiodic p y) :
    Aperiodic p (x + y) := by
  let _ : Algebra (ZMod p) B := ZMod.algebra _ _
  by_contra h
  have h' := (not_aperiodic_iff (ZMod p)).mp h
  have h'' := (not_aperiodic_iff (ZMod p)).mp hy
  exact hx.transcendental (ZMod p) (by simpa only [add_sub_cancel_right] using h'.sub h'')

/-- A function regular at a place with nonconstant residue. -/
def AperiodicResidue (p : ℕ) (W : ValuationSubring B) (b : B) : Prop :=
  ∃ hb : b ∈ W, Aperiodic p (residue W ⟨b, hb⟩)

variable {W V : ValuationSubring B}

theorem AperiodicResidue.inv (hx : AperiodicResidue p W x) : AperiodicResidue p W x⁻¹ := by
  obtain ⟨h, hh⟩ := hx
  have hn : residue W ⟨x, h⟩ ≠ 0 := by
    intro he
    apply Nat.zero_ne_one
    apply hh
    change residue W ⟨x, h⟩ ^ p ^ 0 = residue W ⟨x, h⟩ ^ p ^ 1
    rw [he, pow_zero, pow_one, pow_one, zero_pow hp.out.ne_zero]
  obtain ⟨hi, he⟩ := residue_inverse W h hn
  exact ⟨hi, by rw [he]; exact hh.inv⟩

variable [CharP B p]

theorem AperiodicResidue.add_of_not (hx : AperiodicResidue p W x)
    (hy : y ∈ W) (hn : ¬ AperiodicResidue p W y) : AperiodicResidue p W (x + y) := by
  obtain ⟨h, hh⟩ := hx
  have : CharP (ResidueField W) p := residue_charP _
  refine ⟨W.add_mem _ _ h hy, ?_⟩
  change Aperiodic p (residue W ((⟨x, h⟩ : W) + ⟨y, hy⟩))
  rw [map_add]
  exact hh.add_of_not (fun h' ↦ hn ⟨hy, h'⟩)

omit [CharP B p] in
theorem exists_aperiodic_integral (h : ∃ x, AperiodicResidue p W x) (V : ValuationSubring B) :
    ∃ y, AperiodicResidue p W y ∧ y ∈ V := by
  obtain ⟨x, hx⟩ := h
  rcases V.mem_or_inv_mem x with hy | hy
  · exact ⟨x, hx, hy⟩
  exact ⟨_, hx.inv, hy⟩

/-- Two places with transcendental residues always have a function
with transcendental residue at both. No approximation is needed. -/
theorem simultaneous_aperiodic (hw : ∃ x, AperiodicResidue p W x)
    (hv : ∃ y, AperiodicResidue p V y) :
    ∃ z, AperiodicResidue p W z ∧ AperiodicResidue p V z := by
  obtain ⟨x, hx, hx'⟩ := exists_aperiodic_integral hw V
  obtain ⟨y, hy, hy'⟩ := exists_aperiodic_integral hv W
  by_cases h : AperiodicResidue p W y
  · exact ⟨_, h, hy⟩
  by_cases g : AperiodicResidue p V x
  · exact ⟨_, hx, g⟩
  exact ⟨_, hx.add_of_not hy' h, by rw [add_comm]; exact hy.add_of_not hx' g⟩

/-- The functions with nonconstant reduction at a single place
generate the entire ambient field, including all constants. -/
theorem closure_aperiodic (hw : ∃ x, AperiodicResidue p W x) :
    Subfield.closure {x | AperiodicResidue p W x} = ⊤ := by
  let R := Subfield.closure {x | AperiodicResidue p W x}
  have hm (x : B) (hx : x ∈ W) : x ∈ R := by
    by_cases h : AperiodicResidue p W x
    · exact Subfield.subset_closure h
    obtain ⟨y, hy⟩ := hw
    have ht : y + x ∈ R := Subfield.subset_closure (hy.add_of_not hx h)
    simpa only [add_sub_cancel_left] using R.sub_mem ht (Subfield.subset_closure hy)
  refine top_unique (fun x _ ↦ ?_)
  rcases W.mem_or_inv_mem x with h | h
  · exact hm x h
  simpa only [inv_inv] using R.inv_mem (hm _ h)

end Nyll.NeukirchUchida.Positive
