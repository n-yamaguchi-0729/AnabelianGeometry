/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAuxiliarySource
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelRows

/-! # Changes of distinguished points within prescribed auxiliary tuples -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {n k : ℕ}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- The coefficients of the change in the main output after one of the
entries of each auxiliary tuple is selected as the new distinguished point. -/
noncomputable def selectionWeights (m : ℕ) (l : Cells n → Fin (k + 1)) (j : Fin 3) :
    CellCoordinates k n → ℤ :=
  m • ((∑ i : Fin 3, ∑ r : Fin n, Pi.single ((i, j, r), (0 : Fin (k + 1))) (1 : ℤ)) -
    ∑ i : Fin 3, ∑ r : Fin n, Pi.single ((i, j, r), l (i, j, r)) (1 : ℤ))

theorem selectionWeights_sum (m : ℕ) (l : Cells n → Fin (k + 1)) (j : Fin 3)
    (t : CellCoordinates k n → Place K F) :
    ∑ c, selectionWeights m l j c • pt[t c] =
      m • (auxiliarySum (auxiliaryPoint t) j -
        auxiliarySum (fun i => t (i, l i)) j) := by
  change weightedSum (fun c => pt[t c]) (selectionWeights m l j) = _
  simp only [selectionWeights, map_nsmul, map_sub, map_sum, weightedSum_single,
    auxiliarySum, auxiliaryPoint]

/-- A changed selection permits every single difference of points, by keeping
all source coordinates equal except for the selected entry in one cell. -/
theorem exists_single_selection_difference (l : Cells n → Fin (k + 1))
    (i j : Fin 3) (r : Fin n) (hl : l (i, j, r) ≠ 0) (Q R : Place K F) :
    ∃ t : CellCoordinates k n → Place K F,
      auxiliarySum (auxiliaryPoint t) j - auxiliarySum (fun a => t (a, l a)) j =
        pt[Q] - pt[R] := by
  let c : Cells n := (i, j, r)
  let t : CellCoordinates k n → Place K F :=
    Function.update (fun _ => Q) (c, l c) R
  have hz (a : Cells n) : auxiliaryPoint t a = Q := by
    have h : (a, (0 : Fin (k + 1))) ≠ (c, l c) := fun h => hl (congrArg Prod.snd h).symm
    rw [auxiliaryPoint, show t = Function.update (fun _ => Q) (c, l c) R from rfl,
      Function.update_of_ne h]
  have ht (a : Cells n) (h : a ≠ c) : t (a, l a) = Q := by
    unfold t
    rw [Function.update_of_ne (show (a, l a) ≠ (c, l c) from fun he => h (congrArg Prod.fst he))]
  have hc : t (c, l c) = R := Function.update_self _ _ _
  refine ⟨t, ?_⟩
  rw [auxiliarySum, auxiliarySum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
    · change pt[auxiliaryPoint t c] - pt[t (c, l c)] = _
      rw [hz, hc]
    · intro s _ hs
      have h : (i, j, s) ≠ c := fun he => hs (congrArg (fun a : Cells n => a.2.2) he)
      rw [hz, ht _ h, sub_self]
  · intro b _ hb
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h : (b, j, s) ≠ c := fun he => hb (congrArg Prod.fst he)
    rw [hz, ht _ h, sub_self]

end AlgebraicCurve.Divisor.ThetaCycle
