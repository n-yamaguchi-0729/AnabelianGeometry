/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.OpenDescent

/-! # Open stabilizers of finitely generated fields over finite fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {K L A : Type*} [Field K] [Field L] [Field A]
    [Algebra K A] [Algebra.IsAlgebraic K A]
    (l : Type*) [Field l] [Finite l] [Algebra l L] [Algebra.EssFiniteType l L]

include l in
/-- Over an algebraic extension the pointwise stabilizer of any
embedded function field over a finite field contains an open subgroup.
There is no compatibility assumption on the two coefficient fields. -/
theorem exists_open_fixes_image (i : L →+* A) :
    ∃ H : OpenSubgroup Gal(A/K), ∀ g ∈ H, ∀ x : L, g (i x) = i x := by
  obtain ⟨t, ht, he⟩ := fg_def.mp (fg_top l L)
  let s := t ∪ Set.range (algebraMap l L)
  have : Finite s := (ht.union (Set.finite_range _)).to_subtype
  let S := ⨅ y : s, MulAction.stabilizer Gal(A/K) (i y)
  have hS : IsOpen (S : Set Gal(A/K)) := by
    unfold S
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun y ↦ stabilizer_isOpen_of_isIntegral (i y)
  refine ⟨⟨S, hS⟩, ?_⟩
  intro g hg x
  have hfix (a : L) (ha : a ∈ s) : g (i a) = i a := Subgroup.mem_iInf.mp (show g ∈ S from hg)
    ⟨a, ha⟩
  have hx : x ∈ adjoin l t := he.symm ▸ IntermediateField.mem_top
  induction hx using adjoin_induction with
  | mem a ha => exact hfix a (Or.inl ha)
  | algebraMap c => exact hfix _ (Or.inr ⟨c, rfl⟩)
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

end Nyll.NeukirchUchida.Positive
