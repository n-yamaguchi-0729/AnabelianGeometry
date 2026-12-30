/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Quot
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Tactic.Group

/-!
# Double cosets retained by a quotient of a covering fundamental group

The cover subgroup is the full preimage of the retained cover subgroup. Thus
passage to the quotient preserves its double cosets with each inertia group.
The representative formula gives the comparison with the original deck action.
-/

@[expose] public section

namespace EtaleFundamentalGroups.Inertia

variable {A B : Type*} [Group A] [Group B]

/-- A retained double-coset relation lifts to the exact preimage on the left,
and to the original inertia subgroup on the right. -/
theorem coverDoubleCoset_rel_iff
    (q : A →* B) (H : Subgroup B) (I : Subgroup A) (a b : A) :
    DoubleCoset.setoid (H : Set B) (I.map q : Set B) (q a) (q b) ↔
      DoubleCoset.setoid (H.comap q : Set A) (I : Set A) a b := by
  rw [DoubleCoset.rel_iff, DoubleCoset.rel_iff]
  constructor
  · rintro ⟨h, hh, _, ⟨i, hi, rfl⟩, hab⟩
    let h₀ := b * (a * i)⁻¹
    have hh₀ : q h₀ = h := by
      change q (b * (a * i)⁻¹) = h
      rw [map_mul, map_inv, map_mul, hab]
      group
    refine ⟨h₀, ?_, i, hi, ?_⟩
    · change q h₀ ∈ H
      exact hh₀.symm ▸ hh
    · change b = b * (a * i)⁻¹ * a * i
      rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨h, hh, i, hi, rfl⟩
    exact ⟨q h, hh, q i, ⟨i, hi, rfl⟩, by rw [map_mul, map_mul]⟩

/-- A surjective fundamental group quotient identifies the original double
cosets of the exact cover preimage with the retained double cosets. -/
noncomputable def retainedCoverDoubleCosetEquiv
    (q : A →* B) (hq : Function.Surjective q) (H : Subgroup B) (I : Subgroup A) :
    DoubleCoset.Quotient (H.comap q : Set A) (I : Set A) ≃
      DoubleCoset.Quotient (H : Set B) (I.map q : Set B) := by
  let f : DoubleCoset.Quotient (H.comap q : Set A) (I : Set A) →
      DoubleCoset.Quotient (H : Set B) (I.map q : Set B) :=
    Quotient.map' q (fun a b h => (coverDoubleCoset_rel_iff q H I a b).mpr h)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    apply Quotient.sound
    exact (coverDoubleCoset_rel_iff q H I x y).mp (Quotient.exact h)
  · intro b
    refine Quotient.inductionOn b ?_
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨DoubleCoset.mk (H.comap q) I x, rfl⟩

/-- The retained double coset of an original representative is represented
by its original group image. -/
@[simp] theorem retainedCoverDoubleCosetEquiv_mk
    (q : A →* B) (hq : Function.Surjective q) (H : Subgroup B) (I : Subgroup A) (a : A) :
    retainedCoverDoubleCosetEquiv q hq H I (DoubleCoset.mk (H.comap q) I a) =
      DoubleCoset.mk H (I.map q) (q a) := rfl

/-- A marked group equivalence preserving the cover subgroup and carrying
inertia to a specified conjugate induces the corresponding map of double
cosets. The representative formula retains left multiplication by deck lifts. -/
noncomputable def markedCoverDoubleCosetEquiv
    (e : A ≃* B) (H : Subgroup A) (K : Subgroup B)
    (I : Subgroup A) (J : Subgroup B) (d : B)
    (hH : H.map e.toMonoidHom = K)
    (hI : (I.map e.toMonoidHom).map (MulAut.conj d).toMonoidHom = J) :
    DoubleCoset.Quotient (H : Set A) (I : Set A) ≃
      DoubleCoset.Quotient (K : Set B) (J : Set B) := by
  have hrel (a b : A) :
      DoubleCoset.setoid (K : Set B) (J : Set B) (e a * d⁻¹) (e b * d⁻¹) ↔
        DoubleCoset.setoid (H : Set A) (I : Set A) a b := by
    rw [DoubleCoset.rel_iff, DoubleCoset.rel_iff]
    constructor
    · rintro ⟨k, hk, j, hj, hab⟩
      obtain ⟨h, hh, rfl⟩ := hH.ge hk
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hI.ge hj
      change e b * d⁻¹ = e h * (e a * d⁻¹) * (d * e i * d⁻¹) at hab
      refine ⟨h, hh, i, hi, e.injective ?_⟩
      calc
        e b = (e b * d⁻¹) * d := (inv_mul_cancel_right (e b) d).symm
        _ = (e h * (e a * d⁻¹) * (d * e i * d⁻¹)) * d := congrArg (· * d) hab
        _ = e h * e a * e i := by group
        _ = e (h * a * i) := by rw [map_mul, map_mul]
    · rintro ⟨h, hh, i, hi, rfl⟩
      refine ⟨e h, hH.le ⟨h, hh, rfl⟩, d * e i * d⁻¹,
        hI.le ⟨e i, ⟨i, hi, rfl⟩, rfl⟩, ?_⟩
      rw [map_mul, map_mul]
      group
  let f : DoubleCoset.Quotient (H : Set A) (I : Set A) →
      DoubleCoset.Quotient (K : Set B) (J : Set B) :=
    Quotient.map' (fun a => e a * d⁻¹) (fun a b h => (hrel a b).mpr h)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact Quotient.sound ((hrel x y).mp (Quotient.exact h))
  · intro b
    refine Quotient.inductionOn b ?_
    intro y
    refine ⟨DoubleCoset.mk H I (e.symm (y * d)), ?_⟩
    change DoubleCoset.mk K J (e (e.symm (y * d)) * d⁻¹) = DoubleCoset.mk K J y
    rw [e.apply_symm_apply, mul_inv_cancel_right]

/-- The marked double-coset comparison on representatives. -/
@[simp] theorem markedCoverDoubleCosetEquiv_mk
    (e : A ≃* B) (H : Subgroup A) (K : Subgroup B)
    (I : Subgroup A) (J : Subgroup B) (d : B)
    (hH : H.map e.toMonoidHom = K)
    (hI : (I.map e.toMonoidHom).map (MulAut.conj d).toMonoidHom = J) (a : A) :
    markedCoverDoubleCosetEquiv e H K I J d hH hI (DoubleCoset.mk H I a) =
      DoubleCoset.mk K J (e a * d⁻¹) := rfl

end EtaleFundamentalGroups.Inertia
