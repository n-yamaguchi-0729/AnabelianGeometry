/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.NormConjugates

/-! # Norm coordinates fixing all translates of the projection -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Module

universe u v w

variable (R : Type u) (N : Type v) (A : Type w) [Field R] [Field N] [Field A]
    [Algebra R N] [Algebra R A] [Algebra N A] [IsScalarTower R N A]
    [FiniteDimensional R N] [IsAlgClosed A] [Algebra.IsAlgebraic R A]
    {C : Type*} [Field C] {a : C →+* A} {w : Finset C}

/-- The projection degree controls the number of norm factors and the
translate threshold simultaneously. Each coordinate fixes every translate
pointwise even if it moves the remaining algebraic constants. -/
theorem exists_projection_conjugates (d : ℕ)
    (hd : finrank R N ≤ d) (hn : 2 * finrank R N < w.card)
    (hw : ∀ c ∈ w, a c ∈ Set.range (algebraMap R A)) :
    ∃ (E : IntermediateField R A) (_ : FiniteDimensional R E)
      (I : Type (max v w)) (_ : Fintype I) (o : I)
      (g : I → RingAut A) (σ : I → N →ₐ[R] E),
      Fintype.card I = finrank R N ∧ Fintype.card I ≤ d ∧
      2 * Fintype.card I < w.card ∧ g o = 1 ∧
      (∀ i c, g i (algebraMap R A c) = algebraMap R A c) ∧
      (∀ i, ∀ c ∈ w, g i (a c) = a c) ∧
      (∀ i x, algebraMap E A (σ i x) = g i (algebraMap N A x)) ∧
      ∀ x : N, algebraMap R E (Algebra.norm R x) = ∏ i, σ i x := by
  have : IsAlgClosure R A := ⟨inferInstance, inferInstance⟩
  obtain ⟨E, hE, I, hi, o, g, σ, hcard, ho, hg, hσ, hnorm⟩ := exists_norm_conjugates R N A
  refine ⟨E, hE, I, hi, o, g, σ, hcard, hcard.le.trans hd, ?_, ho, hg, ?_, hσ, hnorm⟩
  · rwa [hcard]
  · intro i c hc
    obtain ⟨y, hy⟩ := hw c hc
    rw [← hy, hg]

end Nyll.NeukirchUchida.Positive
