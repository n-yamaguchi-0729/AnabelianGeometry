/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAuxiliarySource
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Three disjoint blocks of auxiliary points for each pair of main indices -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {g k : ℕ} {K F : Type u} [Field K] [Field F] [Algebra K F]

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- The reserved cell for the r-th point of main output j in block b. -/
def blockCell (i b j : Fin 3) (r : Fin g) : Cells (3 * g) :=
  (i, j, finProdFinEquiv (b, r))

/-- Simultaneously reserve g points in each of the three main outputs. -/
def Reserved (i b : Fin 3) (d : Cells (3 * g)) : Prop :=
  d.1 = i ∧ ((finProdFinEquiv : Fin 3 × Fin g ≃ _).symm d.2.2).1 = b

theorem reserved_blockCell (i b j : Fin 3) (r : Fin g) :
    Reserved i b (blockCell i b j r) := by
  simp only [Reserved, blockCell, Equiv.symm_apply_apply, and_self]

theorem Reserved.exists_blockCell {i b : Fin 3} {d : Cells (3 * g)} (h : Reserved i b d) :
    ∃ (j : Fin 3) (r : Fin g), blockCell i b j r = d := by
  obtain ⟨a, j, s⟩ := d
  let e : Fin 3 × Fin g ≃ Fin (3 * g) := finProdFinEquiv
  change a = i ∧ (e.symm s).1 = b at h
  refine ⟨j, (e.symm s).2, ?_⟩
  change (i, j, e (b, (e.symm s).2)) = _
  rw [← h.1, ← h.2, Prod.mk.eta, Equiv.apply_symm_apply]

theorem blockCell_injective (i b : Fin 3) :
    Function.Injective (fun a : Fin 3 × Fin g => blockCell i b a.1 a.2) := by
  intro x y h
  refine Prod.ext (congrArg (fun d : Cells (3 * g) => d.2.1) h) ?_
  have he : finProdFinEquiv (b, x.2) = finProdFinEquiv (b, y.2) :=
    congrArg (fun d : Cells (3 * g) => d.2.2) h
  have he' : (b, x.2) = (b, y.2) := finProdFinEquiv.injective he
  have h₂ := congrArg Prod.snd he'
  exact h₂

theorem blockCell_injective_right (i b j : Fin 3) :
    Function.Injective (blockCell (g := g) i b j) := by
  intro r s h
  have he : (j, r) = (j, s) := blockCell_injective i b h
  have h₂ := congrArg Prod.snd he
  exact h₂

/-- The ordered source points that are left to be recovered by the j-th main equation. -/
def blockPoints (t : CellCoordinates k (3 * g) → Place K F) (i b j : Fin 3)
    (r : Fin g) : Place K F :=
  auxiliaryPoint t (blockCell i b j r)

/-- Agreement off the reserved block leaves exactly the selected g point
differences in the equation for each main output. -/
theorem auxiliarySum_sub_of_agree {t u : CellCoordinates k (3 * g) → Place K F}
    {i b : Fin 3} (h : ∀ d, ¬ Reserved i b d → cellTuple t d = cellTuple u d)
    (j : Fin 3) :
    auxiliarySum (auxiliaryPoint t) j - auxiliarySum (auxiliaryPoint u) j =
      tupleDivisor (blockPoints t i b j) - tupleDivisor (blockPoints u i b j) := by
  have hsum (s : CellCoordinates k (3 * g) → Place K F) (a : Fin 3) :
      ∑ r, pt[auxiliaryPoint s (a, j, r)] =
        ∑ l : Fin 3, ∑ r : Fin g, pt[blockPoints s a l j r] := by
    let e : Fin 3 × Fin g ≃ Fin (3 * g) := finProdFinEquiv
    exact (Equiv.sum_comp e (fun r => pt[auxiliaryPoint s (a, j, r)])).symm.trans
      (Fintype.sum_prod_type _)
  rw [auxiliarySum, auxiliarySum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [hsum t, hsum u, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · rfl
    · intro l _ hl
      apply sub_eq_zero.mpr
      refine Finset.sum_congr rfl fun r _ => ?_
      have hn : ¬ Reserved i b (blockCell i l j r) :=
        fun he => hl ((reserved_blockCell i l j r).2.symm.trans he.2)
      exact congrArg (fun P => pt[P]) (congrFun (h _ hn) 0)
  · intro a _ ha
    apply sub_eq_zero.mpr
    refine Finset.sum_congr rfl fun r _ => ?_
    have hn : ¬ Reserved i b (a, j, r) := fun he => ha he.1
    exact congrArg (fun P => pt[P]) (congrFun (h _ hn) 0)

end AlgebraicCurve.Divisor.ThetaCycle
