/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAuxiliaryBlocks
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGenericTranslate
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelRows

/-! # Equal numbers of free coordinates in a comparison of two cyclic solutions

One entry of each reserved tail can be omitted once both distinguished
points are fixed. In main output j this frees g entries, which are used
for the competing main point and an ordered theta representative.
-/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {k : ℕ}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- The number of points of each cell is k + 2. -/
abbrev BlockCells (k : ℕ) := Cells (3 * (k + 2))

/-- Common point coordinates of the original and comparison arrays. -/
abbrev BlockCoordinates (k : ℕ) := CellCoordinates (k + 1) (3 * (k + 2))

/-- An omitted position in each reserved tail. Values in other cells are irrelevant. -/
abbrev Omission (k : ℕ) := BlockCells k → Fin (k + 1)

/-- The omitted positions, ordered by main output and replicate. -/
def mainSlot (i b : Fin 3) (o : Omission k) (j : Fin 3) (r : Fin (k + 2)) :
    BlockCoordinates k :=
  (blockCell i b j r, (o (blockCell i b j r)).succ)

theorem mainSlot_injective (i b : Fin 3) (o : Omission k) :
    Function.Injective (fun a : Fin 3 × Fin (k + 2) => mainSlot i b o a.1 a.2) := by
  intro x y h
  exact blockCell_injective i b (congrArg Prod.fst h)

/-- Main point recovered from the first reserved slot of a main output. -/
def alternativePoint (i b : Fin 3) (o : Omission k) (u : BlockCoordinates k → Place K F)
    (j : Fin 3) : Place K F :=
  u (mainSlot i b o j 0)

/-- Ordered competing main divisor recovered from the remaining reserved slots. -/
noncomputable def alternativeDivisor (i b : Fin 3) (o : Omission k)
    (u : BlockCoordinates k → Place K F) (j : Fin 3) : Divisor K F :=
  tupleDivisor (fun a : Fin (k + 1) => u (mainSlot i b o j a.succ))

/-- Translation taking the original auxiliary theta class to its competing class. -/
noncomputable def cellShift (P Q Z Y : Place K F) : Divisor K F :=
  pt[P] - pt[Q] + pt[Z] - pt[Y]

/-- The selected tail is recorded except for one finite-valued coordinate. -/
def Retained (P Q : Place K F) (t u : Fin (k + 2) → Place K F) (o : Fin (k + 1)) : Prop :=
  ¬ IsPrincipal (cellShift P Q (t 0) (u 0)) ∧
    ExceptionalCoordinate (fun v => OnTheta (tupleDivisor v + cellShift P Q (t 0) (u 0)))
      (Fin.tail t) o ∧ ∀ a, a ≠ o → t a.succ = u a.succ

/-- Comparison of a source array t with a candidate u in a fixed choice
of reserved block and omitted positions. -/
def Comparison (m : ℕ) (X : Fin 3 → Divisor K F) (P : Fin 3 → Place K F)
    (i b : Fin 3) (o : Omission k) (u t : BlockCoordinates k → Place K F) : Prop :=
  (∀ d, GoodTuple (cellTuple t d)) ∧
  (∀ j, ell (tupleDivisor (blockPoints t i b j)) = 1) ∧
  (∀ j, IsPrincipal (alternativeDivisor i b o u j -
    mainClass m (mainOutput m X P t) (alternativePoint i b o u) (auxiliaryPoint u) j)) ∧
  (∀ d, Reserved i b d →
    Retained (P d.1) (alternativePoint i b o u d.1) (cellTuple t d) (cellTuple u d) (o d)) ∧
  ∀ d, ¬ Reserved i b d →
    CellAgreement (P d.1) (alternativePoint i b o u d.1) (cellTuple t d) (cellTuple u d)

variable [IsAlgClosed K] [IsCurveOver K F]

/-- The generic tests use only the competing main coordinates and the
complete competing tuples outside the reserved block. -/
def RegularComparison (W : Divisor K F) (i b : Fin 3) (o : Omission k)
    (u : BlockCoordinates k → Place K F) : Prop :=
  (∀ j, ReducedStar (alternativeDivisor i b o u j)) ∧
    ¬ IsCriticalCycle W (alternativeDivisor i b o u) (alternativePoint i b o u) ∧
      ∀ d, ¬ Reserved i b d → GoodTuple (cellTuple u d)

end AlgebraicCurve.Divisor.ThetaCycle
