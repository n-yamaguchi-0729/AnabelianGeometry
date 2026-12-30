/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ConstantModel
public import Mathlib.Algebra.Ring.Aut

/-! # Fixing the rational projection after enlarging the constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {M N A C l : Type*} [Field M] [Field N] [Field A] [Field C] [Field l]
    [Algebra M A] [Algebra N A] [Algebra l N]

/-- Transport the base of a rational projection through a change of
constant field. The two conclusions control opposite inclusions between
stabilizers and apply to different choices of automorphism. -/
theorem projection_base_properties (a : C →+* A) (i : l →+* C) (s : Set M) (t : Set N)
    (hi : ∀ z, algebraMap N A (algebraMap l N z) = a (i z))
    (ht : ∀ y ∈ t, ∃ x ∈ s, algebraMap N A y = algebraMap M A x) :
    let R := adjoin l t
    (∀ z, a (i z) ∈ Set.range (algebraMap R A)) ∧
    ∀ g : RingAut A, (∀ z, g (a z) = a z) →
      (∀ x ∈ s, g (algebraMap M A x) = algebraMap M A x) →
      ∀ y, g (algebraMap R A y) = algebraMap R A y := by
  intro R
  refine ⟨fun z ↦ ⟨algebraMap l R z, hi z⟩, ?_⟩
  intro g hg hs y
  have h (x : N) (hx : x ∈ adjoin l t) : g (algebraMap N A x) = algebraMap N A x := by
    induction hx using adjoin_induction with
    | mem u hu =>
      obtain ⟨b, hb, he⟩ := ht u hu
      rw [he, hs _ hb]
    | algebraMap z => rw [hi, hg]
    | mul u v _ _ hu hv => rw [map_mul, map_mul, hu, hv]
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | inv u _ hu => rw [map_inv₀, map_inv₀, hu]
  exact h y y.property

end Nyll.NeukirchUchida.Positive
