/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.FiniteRestrictions
public import Nyll.NeukirchUchida.Positive.SeparatingShift
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.FieldTheory.Finite.Basic

/-! # A separating basis detecting the restriction of every automorphism -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {K A : Type*} [Field K] [Infinite K] [Field A]
    (k R : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    [Field R] [Algebra R A] [Algebra.IsAlgebraic R A] (j : K →+* A)

/-- One can choose the separating basis of an infinite finitely generated field
so that an ambient automorphism over a prescribed base fixing its image
must fix the entire field. -/
theorem exists_detecting_basis (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ s : Set K, IsTranscendenceBasis k (Subtype.val : s → K) ∧
      Algebra.IsSeparable (adjoin k s) K ∧
      ∀ g : Gal(A/R), (∀ y ∈ s, g (j y) = j y) → ∀ y, g (j y) = j y := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  obtain ⟨i⟩ : Nonempty s := by
    by_contra! h
    have : Algebra.IsAlgebraic k K := trdeg_eq_zero_iff.mp (by
      rw [← hs.cardinalMk_eq_trdeg]
      exact Cardinal.mk_eq_zero_iff.mpr h)
    have : Module.Finite k K := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have : Finite K := Module.finite_of_finite k
    exact not_finite K
  obtain ⟨t, ht⟩ := exists_restriction_test k R j p i.val
  let v := (Subtype.val : s → K)
  have : Algebra.IsSeparable (adjoin k (Set.range v)) K := by
    have he : Set.range v = (s : Set K) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact z.property
      · exact fun hy ↦ ⟨⟨_, hy⟩, rfl⟩
    rw [he]
    exact hsep
  obtain ⟨hb, hb'⟩ := separating_shift (p := p) v (fun _ ↦ t) hs
  refine ⟨_, hb.to_subtype_range, hb', fun g hg ↦ ?_⟩
  exact ht g 1 (hg _ (Set.mem_range_self i))

end Nyll.NeukirchUchida.Positive
