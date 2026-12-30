/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCellAgreement
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaTransverseFiber

/-! # Cyclic fibers through prescribed main data -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {n k m : ℕ}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- The coordinates independently chosen for the auxiliary cells, with
one distinguished point followed by k points on theta. -/
abbrev CellCoordinates (k n : ℕ) := Cells n × Fin (k + 1)

/-- The entire ordered tuple of one cell. -/
def cellTuple (t : CellCoordinates k n → Place K F) (i : Cells n) (a : Fin (k + 1)) :
    Place K F := t (i, a)

/-- The distinguished auxiliary point of a cell. -/
def auxiliaryPoint (t : CellCoordinates k n → Place K F) (i : Cells n) : Place K F :=
  t (i, 0)

/-- Main outputs giving the prescribed main theta coordinates. -/
noncomputable def mainOutput (m : ℕ) (X : Fin 3 → Divisor K F) (P : Fin 3 → Place K F)
    (t : CellCoordinates k n → Place K F) (j : Fin 3) : Divisor K F :=
  X j + pt[P j] - pt[P (j + 1)] + m • auxiliarySum (auxiliaryPoint t) j

/-- The prescribed ordered cell contributes its whole divisor and one main point. -/
noncomputable def cellOutput (P : Fin 3 → Place K F) (t : CellCoordinates k n → Place K F)
    (i : Cells n) : Divisor K F :=
  tupleDivisor (cellTuple t i) + pt[P i.1]

theorem mainClass_mainOutput (m : ℕ) (X : Fin 3 → Divisor K F)
    (P : Fin 3 → Place K F) (t : CellCoordinates k n → Place K F) :
    mainClass m (mainOutput m X P t) P (auxiliaryPoint t) = X := by
  funext j
  unfold mainClass mainOutput
  abel

theorem mainClass_same_points (m : ℕ) (X : Fin 3 → Divisor K F)
    (P : Fin 3 → Place K F) (t : CellCoordinates k n → Place K F)
    (Z : Cells n → Place K F) (j : Fin 3) :
    mainClass m (mainOutput m X P t) P Z j =
      X j + m • (auxiliarySum (auxiliaryPoint t) j - auxiliarySum Z j) := by
  rw [mainClass, mainOutput, smul_sub]
  abel

theorem cellClass_cellOutput (P Q : Fin 3 → Place K F)
    (t : CellCoordinates k n → Place K F) (Z : Cells n → Place K F) (i : Cells n) :
    cellClass (cellOutput P t) Q Z i = alternativeClass (P i.1) (Q i.1)
      (cellTuple t i) (Z i) := rfl

theorem cellClass_same_point (P : Fin 3 → Place K F) (t : CellCoordinates k n → Place K F)
    (Z : Cells n → Place K F) (i : Cells n) :
    cellClass (cellOutput P t) P Z i = tupleDivisor (cellTuple t i) - pt[Z i] := by
  rw [cellClass, cellOutput, add_sub_cancel_right]

variable [IsAlgClosed K] [IsCurveOver K F]

/-- For fixed main points a competing distinguished point must be one
of the original g entries. This uses uniqueness of the effective cell divisor. -/
theorem exists_cell_selection (P : Fin 3 → Place K F)
    {t : CellCoordinates k n → Place K F} (ht : ∀ i, GoodTuple (cellTuple t i))
    {Z : Cells n → Place K F} (hz : ∀ i, OnTheta (cellClass (cellOutput P t) P Z i)) :
    ∃ l : Cells n → Fin (k + 1), Z = fun i => t (i, l i) := by
  have hr (i : Cells n) : Z i ∈ Set.range (cellTuple t i) := by
    have h := (hz i).2
    rw [cellClass_same_point] at h
    have hm := (ell_sub_point_pos_iff_mem_support (ht i).1
      (mem_own_completeLinearSystem (tupleDivisor_nonneg (cellTuple t i))) (Z i)).mp h
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hm) (tupleDivisor_apply_of_notMem hn)
  choose l hl using hr
  exact ⟨l, (funext hl).symm⟩

/-- The chosen auxiliary points are a transverse solution if the prescribed
main data and the chosen cell tuples are good. -/
theorem prescribed_transverse (m : ℕ) (hk : k + 1 = genusFF K F) (W : Divisor K F)
    (X : Fin 3 → Divisor K F) (P : Fin 3 → Place K F)
    (hx : ∀ j, ReducedStar (X j)) (hn : ¬ IsCriticalCycle W X P)
    {t : CellCoordinates k n → Place K F} (ht : ∀ i, GoodTuple (cellTuple t i)) :
    Transverse m W (mainOutput m X P t) (cellOutput P t) P (auxiliaryPoint t) := by
  rw [Transverse, mainClass_mainOutput]
  refine ⟨hx, hn, fun i => ?_⟩
  rw [cellClass_same_point]
  let u := cellTuple t i
  have he : tupleDivisor (cellTuple t i) - pt[auxiliaryPoint t i] =
      tupleDivisor (Fin.tail u) := by
    change tupleDivisor u - pt[u 0] = _
    have h := tupleDivisor_cons (u 0) (Fin.tail u)
    rw [Fin.cons_self_tail] at h
    rw [h, add_sub_cancel_left]
  rw [he]
  apply (goodTuple_cons_iff hk (u 0) (Fin.tail u)).mp
  rw [Fin.cons_self_tail]
  exact ht i

end AlgebraicCurve.Divisor.ThetaCycle
