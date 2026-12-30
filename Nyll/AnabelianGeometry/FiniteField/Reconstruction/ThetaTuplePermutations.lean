/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaReducedTuple
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGenusSum
public import Mathlib.Data.Finite.Perm

/-! # Counting ordered presentations of a reduced theta class -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {I : Type*} [Fintype I]

/-- Reordering a tuple does not change its divisor. -/
theorem tupleDivisor_comp_perm (t : I → Place K F) (σ : Equiv.Perm I) :
    tupleDivisor (t ∘ σ) = tupleDivisor t :=
  Equiv.sum_comp σ fun i => (Finsupp.single (t i) 1 : Divisor K F)

/-- Equal reduced divisors differ only by the ordering of the tuple. -/
theorem exists_perm_of_tupleDivisor_eq {t s : I → Place K F}
    (hs : Function.Injective s) (he : tupleDivisor s = tupleDivisor t) :
    ∃ σ : Equiv.Perm I, t ∘ σ = s := by
  have hm (i : I) : s i ∈ Set.range t := by
    by_contra h
    have h₁ := tupleDivisor_apply_of_injective hs i
    rw [he, tupleDivisor_apply_of_notMem h] at h₁
    exact zero_ne_one h₁
  choose f hf using hm
  have hi : Function.Injective f := by
    intro i j h
    exact hs ((hf i).symm.trans ((congrArg t h).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), funext hf⟩

/-- Ordered presentations of the effective representative of a theta class. -/
abbrev Presentations (D : Divisor K F) :=
  {t : Fin (genusFF K F - 1) → Place K F // tupleDivisor t ∈ completeLinearSystem D}

variable [IsAlgClosed K] [IsCurveOver K F] {D : Divisor K F}

/-- The orderings of a reduced regular theta representative form a
torsor under permutations, independently of the characteristic. -/
theorem ReducedStar.exists_permutations_equiv (p : Place K F) (h : ReducedStar D) :
    Nonempty (Equiv.Perm (Fin (genusFF K F - 1)) ≃ Presentations D) := by
  obtain ⟨E, he, he'⟩ := (ell_eq_one_iff_unique_representative p D).mp h.1.2
  have hd : E.degree = ((genusFF K F - 1 : ℕ) : ℤ) := by
    have h₁ := (degree_of_mem_completeLinearSystem he).trans h.1.1
    have h₂ := degree_nonneg_of_nonneg he.1
    omega
  obtain ⟨t, ht⟩ := exists_tuple_sum_eq_of_effective he.1 hd
  change tupleDivisor t = E at ht
  subst E
  have hi := (reducedStar_iff_injective h.1 he).mp h
  let f : Equiv.Perm (Fin (genusFF K F - 1)) → Presentations D := fun σ =>
    ⟨t ∘ σ, by rw [tupleDivisor_comp_perm]; exact he⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro σ τ hστ
    exact Equiv.ext fun i => hi (congrFun (congrArg Subtype.val hστ) i)
  · rintro ⟨s, hs⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_tupleDivisor_eq
      ((reducedStar_iff_injective h.1 hs).mp h) (he' _ hs)
    exact ⟨σ, Subtype.ext hσ⟩

/-- The number of choices of ordering depends only on the genus. -/
theorem ReducedStar.card_presentations (p : Place K F) (h : ReducedStar D) :
    Nat.card (Presentations D) = Nat.factorial (genusFF K F - 1) := by
  obtain ⟨e⟩ := h.exists_permutations_equiv p
  rw [← Nat.card_congr e, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

end AlgebraicCurve.Divisor.ThetaCycle
