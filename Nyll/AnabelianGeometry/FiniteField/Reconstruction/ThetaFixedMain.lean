/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCellSelection
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaClosedCombination

/-! # Excluding other points of a cyclic fiber with the same main coordinates -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {n k m : ℕ}
  {X : Fin 3 → Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- The only condition on the multiplier needed for the fixed main point argument. -/
def AvoidsTheta (m : ℕ) (X : Fin 3 → Divisor K F) : Prop :=
  ∀ j, ∃ Q R : Place K F, ¬ OnTheta (X j + m • (pt[Q] - pt[R]))

variable [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

private theorem eventually_selection_trivial (h : AvoidsTheta m X)
    (P : Fin 3 → Place K F) (l : Cells n → Fin (k + 1)) :
    ∀ᶠ t : CellCoordinates k n → Place K F in indexedCofinite _,
      (∀ j, OnTheta (mainClass m (mainOutput m X P t) P (fun a => t (a, l a)) j)) →
        l = 0 := by
  by_cases hl : l = 0
  · exact Eventually.of_forall fun _ _ => hl
  obtain ⟨⟨i, j, r⟩, hi⟩ := Function.ne_iff.mp hl
  obtain ⟨Q, R, hr⟩ := h j
  obtain ⟨t, ht⟩ := exists_single_selection_difference l i j r hi Q R
  have hn : ¬ OnTheta (X j + ∑ c, selectionWeights m l j c • pt[t c]) := by
    rwa [selectionWeights_sum, ht]
  refine (eventually_not_onTheta_indexed_sum (P 0) (selectionWeights m l j) t hn).mono ?_
  intro s hs hj
  rw [selectionWeights_sum, ← mainClass_same_points m X P] at hs
  exact (hs (hj j)).elim

/-- For general ordered cells whose divisors are nonspecial, any competing
solution with unchanged main points has the original distinguished points. -/
theorem eventually_fixed_main_unique (h : AvoidsTheta m X) (P : Fin 3 → Place K F)
    (k n : ℕ) :
    ∀ᶠ t : CellCoordinates k n → Place K F in indexedCofinite _,
      (∀ i, GoodTuple (cellTuple t i)) →
        ∀ Z, (P, Z) ∈ support m (mainOutput m X P t) (cellOutput P t) →
          Z = auxiliaryPoint t := by
  have hall := eventually_all.mpr
    (fun l : Cells n → Fin (k + 1) => eventually_selection_trivial h P l)
  refine hall.mono ?_
  intro t h₀ ht Z hz
  obtain ⟨l, rfl⟩ := exists_cell_selection P ht hz.2
  have he := h₀ l hz.1
  rw [he]
  rfl

end AlgebraicCurve.Divisor.ThetaCycle
