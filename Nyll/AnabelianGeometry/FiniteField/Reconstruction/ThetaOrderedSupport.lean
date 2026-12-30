/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaTuplePermutations

/-! # Comparison with the ordered Abel sum map -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {n m : ℕ}
  {A A' : Fin 3 → Divisor K F} {C C' : Cells n → Divisor K F}

/-- A separate permutation of each row and of each auxiliary cell. -/
abbrev Orderings (g n : ℕ) :=
  (Fin 3 → Equiv.Perm (Fin (g - 1))) × (Cells n → Equiv.Perm (Fin (g - 1)))

/-- The same fiber with ordered lists of points as its theta coordinates. -/
abbrev OrderedSupport (m : ℕ) (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F) :=
  Σ t : support m A C,
    ((j : Fin 3) → Presentations (mainClass m A t.val.1 t.val.2 j)) ×
      ((i : Cells n) → Presentations (cellClass C t.val.1 t.val.2 i))

variable [IsAlgClosed K] [IsCurveOver K F]

/-- Ordering the regular reduced representatives produces a constant
number of copies of each point, including in characteristic two. -/
theorem Admissible.exists_orderedSupport_equiv (p : Place K F) (h : Admissible m A C) :
    Nonempty (OrderedSupport m A C ≃ support m A C × Orderings (genusFF K F) n) := by
  classical
  refine ⟨Equiv.sigmaEquivProdOfEquiv fun t => ?_⟩
  obtain ⟨hx, ht⟩ := h.2 t.val t.property
  exact Equiv.prodCongr
    (Equiv.piCongrRight fun j => (Classical.choice ((hx j).exists_permutations_equiv p)).symm)
    (Equiv.piCongrRight fun i => (Classical.choice ((ht i).exists_permutations_equiv p)).symm)

/-- The ordered support of an admissible fiber is finite. -/
theorem Admissible.finite_orderedSupport (p : Place K F) (h : Admissible m A C) :
    Finite (OrderedSupport m A C) := by
  obtain ⟨e⟩ := h.exists_orderedSupport_equiv p
  have : Finite (support m A C) := h.1.to_subtype
  exact Finite.of_injective e e.injective

/-- The order factor depends on the genus and the number of auxiliary
cells only, so it cancels in comparisons of fibers. -/
theorem Admissible.card_orderedSupport (p : Place K F) (h : Admissible m A C) :
    Nat.card (OrderedSupport m A C) =
      (support m A C).ncard * Nat.card (Orderings (genusFF K F) n) := by
  obtain ⟨e⟩ := h.exists_orderedSupport_equiv p
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_coe_set_eq]

/-- Comparing two admissible fibers of the ordered Abel sum map is
equivalent to comparing their theta supports. -/
theorem Admissible.card_orderedSupport_le_iff (p : Place K F) (h : Admissible m A C)
    (h' : Admissible m A' C') :
    Nat.card (OrderedSupport m A C) ≤ Nat.card (OrderedSupport m A' C') ↔
      (support m A C).ncard ≤ (support m A' C').ncard := by
  rw [h.card_orderedSupport p, h'.card_orderedSupport p,
    Nat.mul_le_mul_right_iff Nat.card_pos]

/-- The invariant maximality test can be performed entirely on ordered
tuples. No comparison of intersection multiplicities at individual points is needed. -/
theorem full_iff_ordered_maximal (p : Place K F) (h : Admissible m A C) :
    Full m A C ↔ ∀ (A' : Fin 3 → Divisor K F) (C' : Cells n → Divisor K F),
      Admissible m A' C' → Nat.card (OrderedSupport m A' C') ≤ Nat.card (OrderedSupport m A C) :=
  ⟨fun hf B D hd => (hd.card_orderedSupport_le_iff p h).mpr (hf.2 B D hd),
    fun hmax => ⟨h, fun B D hd => (hd.card_orderedSupport_le_iff p h).mp (hmax B D hd)⟩⟩

end AlgebraicCurve.Divisor.ThetaCycle
