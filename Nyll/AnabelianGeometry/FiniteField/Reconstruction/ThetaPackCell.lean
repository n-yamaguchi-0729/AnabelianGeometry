/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaComparisonRows

/-! # Storing one main coordinate in a reserved auxiliary cell -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {k : ℕ}

private theorem alternativeClass_eq_tail_add (P Q Y : Place K F)
    (t : Fin (k + 2) → Place K F) :
    alternativeClass P Q t Y = tupleDivisor (Fin.tail t) + cellShift P Q (t 0) Y := by
  have he := tupleDivisor_cons (t 0) (Fin.tail t)
  rw [Fin.cons_self_tail] at he
  rw [alternativeClass, cellShift, he]
  abel

variable [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- A reserved cell retains its alternative distinguished point, one main
coordinate and all but one original theta point. In every other cell we
record the entire competing tuple. -/
theorem exists_cell_coordinates (hk : k + 2 = genusFF K F) (P Q Y U : Place K F)
    (t : Fin (k + 2) → Place K F) (h : OnTheta (alternativeClass P Q t Y))
    (B : Prop) (hB : B → ¬ IsPrincipal (cellShift P Q (t 0) Y)) :
    ∃ (o : Fin (k + 1)) (v : Fin (k + 2) → Place K F),
      v 0 = Y ∧ (B → Retained P Q t v o ∧ v o.succ = U) ∧
      (¬ B → CellAgreement P Q t v ∧ (GoodTuple v ↔
        ReducedStar (alternativeClass P Q t Y) ∧ GoodCell (alternativeClass P Q t Y) Y)) := by
  by_cases hb : B
  · rw [alternativeClass_eq_tail_add] at h
    obtain ⟨o, ho⟩ := exists_translated_tuple_omission P hk (degree_cellShift P Q (t 0) Y)
      (hB hb) h
    let v : Fin (k + 2) → Place K F := Fin.cons Y (Function.update (Fin.tail t) o U)
    have hz : v 0 = Y := Fin.cons_zero _ _
    refine ⟨o, v, hz, fun _ => ⟨?_, ?_⟩, fun hn => (hn hb).elim⟩
    · rw [Retained, hz]
      refine ⟨hB hb, ho, ?_⟩
      intro a ha
      unfold v
      rw [Fin.cons_succ]
      exact (Function.update_of_ne ha U (Fin.tail t)).symm
    · unfold v
      rw [Fin.cons_succ, Function.update_self]
  · obtain ⟨v, hv, he, hg⟩ := exists_alternative_cell hk h
    exact ⟨0, v, hv, fun h' => (hb h').elim, fun _ => ⟨he, hg⟩⟩

end AlgebraicCurve.Divisor.ThetaCycle
