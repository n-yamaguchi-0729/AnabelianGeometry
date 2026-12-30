/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalData
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGenusSum
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCellTuple

/-! # Ordered coordinates of two effective representatives and one marked point -/

@[expose] public section

namespace AlgebraicCurve.Divisor.CriticalTuple

open ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {m : ℕ}

/-- Coordinates of the first representative. -/
def left (t : Fin (m + m + 1) → Place K F) (i : Fin m) : Place K F :=
  t (Fin.castAdd m i).castSucc

/-- Coordinates of the second representative. -/
def right (t : Fin (m + m + 1) → Place K F) (i : Fin m) : Place K F :=
  t (Fin.natAdd m i).castSucc

/-- The marked point retained in the projection. -/
def mark (t : Fin (m + m + 1) → Place K F) : Place K F :=
  t (Fin.last (m + m))

/-- First divisor of an ordered presentation. -/
noncomputable def first (t : Fin (m + m + 1) → Place K F) : Divisor K F :=
  tupleDivisor (left t)

/-- Second divisor of an ordered presentation. -/
noncomputable def second (t : Fin (m + m + 1) → Place K F) : Divisor K F :=
  tupleDivisor (right t)

/-- Concatenate the two lists in order and put the remaining point last. -/
def pack (x y : Fin m → Place K F) (P : Place K F) : Fin (m + m + 1) → Place K F :=
  Fin.snoc (Fin.append x y) P

theorem left_pack (x y : Fin m → Place K F) (P : Place K F) : left (pack x y P) = x := by
  funext i
  rw [left, pack, Fin.snoc_castSucc, Fin.append_left]

theorem right_pack (x y : Fin m → Place K F) (P : Place K F) : right (pack x y P) = y := by
  funext i
  rw [right, pack, Fin.snoc_castSucc, Fin.append_right]

theorem mark_pack (x y : Fin m → Place K F) (P : Place K F) : mark (pack x y P) = P := by
  rw [mark, pack, Fin.snoc_last]

theorem pack_self (t : Fin (m + m + 1) → Place K F) :
    pack (left t) (right t) (mark t) = t := by
  have h : Fin.append (left t) (right t) = Fin.init t :=
    Fin.append_castAdd_natAdd (m := m) (n := m) (f := Fin.init t)
  rw [pack, h, mark, Fin.snoc_init_self]

variable [IsCurveOver K F] [IsAlgClosed K]

theorem exists_of_critical (hm : m + 1 = genusFF K F)
    {W x y : Divisor K F} {P Q : Place K F} (h : CriticalData W x y P Q) (R : Place K F) :
    ∃ t : Fin (m + m + 1) → Place K F, first t = x ∧ second t = y ∧ mark t = R := by
  obtain ⟨hx, hy, ⟨dx, _⟩, ⟨dy, _⟩, _⟩ := h
  obtain ⟨u, hu⟩ := exists_tuple_sum_eq_of_effective (n := m) hx (by omega)
  obtain ⟨v, hv⟩ := exists_tuple_sum_eq_of_effective (n := m) hy (by omega)
  refine ⟨pack u v R, ?_, ?_, mark_pack u v R⟩
  · rw [first, left_pack]
    exact hu
  · rw [second, right_pack]
    exact hv

end AlgebraicCurve.Divisor.CriticalTuple
