/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCycleSupport

/-! # Integral coefficients of the ordered cyclic Abel map -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

/-- The three main outputs together with one output per auxiliary cell. -/
abbrev Rows (n : ℕ) := Fin 3 ⊕ Cells n

/-- Each row contributes a distinguished point followed by the ordered
presentation of a theta divisor. -/
abbrev Columns (g n : ℕ) := Rows n × Fin ((g - 1) + 1)

variable {B B' : Type*} [AddCommGroup B] [AddCommGroup B']

/-- The three main rows have successive differences of distinguished
points and an auxiliary sum. Each cell also uses its own distinguished
point and the main point attached to the cell. -/
noncomputable def rowCombination (g n m : ℕ) (u : Columns g n → B) : Rows n → B
  | .inl j => (∑ a : Fin (g - 1), u (.inl j, a.succ)) +
      u (.inl j, 0) - u (.inl (j + 1), 0) +
      m • ∑ i : Fin 3, ∑ r : Fin n, u (.inr (i, j, r), 0)
  | .inr i => (∑ a : Fin (g - 1), u (.inr i, a.succ)) +
      u (.inl i.1, 0) + u (.inr i, 0)

/-- The integral matrix of this homomorphism, in the standard basis. -/
noncomputable def coefficients (g n m : ℕ) : Rows n → Columns g n → ℤ :=
  rowCombination g n m (fun c => Pi.single c (1 : ℤ))

/-- The row formulas commute with passage to a quotient or a group of points. -/
theorem map_rowCombination (g n m : ℕ) (f : B →+ B') (u : Columns g n → B)
    (r : Rows n) :
    f (rowCombination g n m u r) = rowCombination g n m (f ∘ u) r := by
  cases r <;>
    simp only [rowCombination, map_sum, map_add, map_sub, map_nsmul, Function.comp_apply]

/-- Evaluate integral weights on a finite tuple in an abelian group. -/
noncomputable def weightedSum {S : Type*} [Fintype S] (u : S → B) : (S → ℤ) →+ B where
  toFun a := ∑ c, a c • u c
  map_zero' := by simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  map_add' := fun a b => by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem weightedSum_single {S : Type*} [Fintype S] [DecidableEq S] (u : S → B) (c : S) :
    weightedSum u (Pi.single c 1) = u c := by
  change ∑ i, (Pi.single c 1 : S → ℤ) i • u i = u c
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c), Pi.single_eq_same, one_smul]
  intro i _ hi
  rw [Pi.single_eq_of_ne hi, zero_smul]

/-- Evaluation of the coefficient matrix on a tuple in any abelian group. -/
theorem rowCombination_eq_sum (g n m : ℕ) (u : Columns g n → B) (r : Rows n) :
    rowCombination g n m u r = ∑ c, coefficients g n m r c • u c := by
  let L := weightedSum u
  let b : Columns g n → Columns g n → ℤ := fun c => Pi.single c 1
  have h : L ∘ b = u := funext (weightedSum_single u)
  change rowCombination g n m u r = L (rowCombination g n m b r)
  rw [map_rowCombination, h]

end AlgebraicCurve.Divisor.ThetaCycle
