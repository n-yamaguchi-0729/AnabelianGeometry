/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSchemePresentation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelFiberTest
public import Nyll.SchemeTheory.Morphisms.PointFibreNeighbourhood

/-! # Counting points of a geometric Abel fiber -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.PointFibre

namespace AlgebraicCurve.Divisor.ThetaCycle.AbelSchemePresentation

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F]
  {n m : ℕ} {p : Place K F} {W : Divisor K F} (P : AbelSchemePresentation n m p W)
  {A A' : Fin 3 → Divisor K F} {C C' : Cells n → Divisor K F}

/-- A point of the support has an ordered realization on the scheme. -/
theorem nonempty_points (hs : (support m A C).Nonempty) :
    Nonempty (Points P.s P.f (P.output A C)) := by
  obtain ⟨u⟩ := abelFiber_nonempty p hs
  exact ⟨(P.fiberEquiv A C).symm u⟩

/-- Finiteness of a geometric fiber implies finiteness of its support. -/
theorem finite_support (hs : (support m A C).Nonempty)
    (hf : Finite (Points P.s P.f (P.output A C))) : (support m A C).Finite :=
  finite_support_of_finite_abelFiber p hs
    (Finite.of_surjective _ (P.fiberEquiv A C).surjective)

/-- Admissibility gives a finite geometric fiber whenever the support is nonempty. -/
theorem finite_points (h : Admissible m A C) (hs : (support m A C).Nonempty) :
    Finite (Points P.s P.f (P.output A C)) := by
  have : Finite (OrderedSupport m A C) := h.finite_orderedSupport p
  let e := (P.fiberEquiv A C).trans (orderedSupportEquivAbelFiber p hs).symm
  exact Finite.of_injective e e.injective

/-- The order of the coordinates contributes a fixed factor to each count. -/
theorem card_points (h : Admissible m A C) (hs : (support m A C).Nonempty) :
    Nat.card (Points P.s P.f (P.output A C)) =
      (support m A C).ncard * Nat.card (Orderings (genusFF K F) n) :=
  (Nat.card_congr (P.fiberEquiv A C)).trans (h.card_abelFiber p hs)

/-- The order factor cancels, including in positive characteristic. -/
theorem card_points_le_iff (h : Admissible m A C) (hs : (support m A C).Nonempty)
    (h' : Admissible m A' C') (hs' : (support m A' C').Nonempty) :
    Nat.card (Points P.s P.f (P.output A C)) ≤ Nat.card (Points P.s P.f (P.output A' C')) ↔
      (support m A C).ncard ≤ (support m A' C').ncard := by
  rw [P.card_points h hs, P.card_points h' hs', Nat.mul_le_mul_right_iff Nat.card_pos]

/-- The purely divisorial fullness condition is geometric maximality
among nonempty admissible supports. -/
theorem full_iff_maximal (h : Admissible m A C) (hs : (support m A C).Nonempty) :
    Full m A C ↔ ∀ (B : Fin 3 → Divisor K F) (D : Cells n → Divisor K F),
      Admissible m B D → (support m B D).Nonempty →
      Nat.card (Points P.s P.f (P.output B D)) ≤ Nat.card (Points P.s P.f (P.output A C)) := by
  constructor
  · intro hf B D hb hne
    exact (P.card_points_le_iff hb hne h hs).mpr (hf.2 B D hb)
  · intro hm
    refine ⟨h, fun B D hb => ?_⟩
    rcases (support m B D).eq_empty_or_nonempty with he | hne
    · rw [he, Set.ncard_empty]
      exact Nat.zero_le _
    exact (P.card_points_le_iff hb hne h hs).mp (hm B D hb hne)

end AlgebraicCurve.Divisor.ThetaCycle.AbelSchemePresentation
