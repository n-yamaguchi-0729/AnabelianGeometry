/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelDegree

/-! # Ordering the theta coordinates of a cyclic fiber -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {n m : ℕ}
  {A : Fin 3 → Divisor K F} {C : Cells n → Divisor K F}

/-- The distinguished points on the three main rows. -/
noncomputable def mainHead (u : Columns (genusFF K F) n → Place K F) (j : Fin 3) : Place K F :=
  u (.inl j, 0)

/-- The distinguished points on the auxiliary rows. -/
noncomputable def cellHead (u : Columns (genusFF K F) n → Place K F) (i : Cells n) : Place K F :=
  u (.inr i, 0)

/-- The remaining points on a row give the ordered presentation of its theta coordinate. -/
noncomputable def rowTail (u : Columns (genusFF K F) n → Place K F) (s : Rows n)
    (a : Fin (genusFF K F - 1)) : Place K F :=
  u (s, a.succ)

/-- Express the ordered theta support as a single tuple of points. -/
noncomputable def orderedPoints (x : OrderedSupport m A C) : Columns (genusFF K F) n → Place K F
  | (.inl j, a) => Fin.cons (α := fun _ => Place K F) (x.1.val.1 j) (x.2.1 j).val a
  | (.inr i, a) => Fin.cons (α := fun _ => Place K F) (x.1.val.2 i) (x.2.2 i).val a

theorem mainHead_orderedPoints (x : OrderedSupport m A C) :
    mainHead (orderedPoints x) = x.1.val.1 := by
  funext j
  simp only [mainHead, orderedPoints, Fin.cons_zero]

theorem cellHead_orderedPoints (x : OrderedSupport m A C) :
    cellHead (orderedPoints x) = x.1.val.2 := by
  funext i
  simp only [cellHead, orderedPoints, Fin.cons_zero]

theorem rowTail_orderedPoints_inl (x : OrderedSupport m A C) (j : Fin 3) :
    rowTail (orderedPoints x) (.inl j) = (x.2.1 j).val := by
  funext a
  simp only [rowTail, orderedPoints, Fin.cons_succ]

theorem rowTail_orderedPoints_inr (x : OrderedSupport m A C) (i : Cells n) :
    rowTail (orderedPoints x) (.inr i) = (x.2.2 i).val := by
  funext a
  simp only [rowTail, orderedPoints, Fin.cons_succ]

/-- All distinguished points and all presentations can be read off from the ordered tuple. -/
theorem orderedPoints_injective :
    Function.Injective (orderedPoints (m := m) (A := A) (C := C)) := by
  rintro ⟨⟨⟨P, Z⟩, h⟩, x, t⟩ ⟨⟨⟨P', Z'⟩, h'⟩, x', t'⟩ he
  have hp : P = P' := by
    simpa only [mainHead_orderedPoints] using congrArg mainHead he
  have hz : Z = Z' := by
    simpa only [cellHead_orderedPoints] using congrArg cellHead he
  subst P' Z'
  have hx : x = x' := by
    funext j
    apply Subtype.ext
    simpa only [rowTail_orderedPoints_inl] using
      congrArg (fun u => rowTail u (.inl j)) he
  have ht : t = t' := by
    funext i
    apply Subtype.ext
    simpa only [rowTail_orderedPoints_inr] using
      congrArg (fun u => rowTail u (.inr i)) he
  subst x' t'
  rfl

/-- Each tail represents the theta class forced by the distinguished points. -/
def RowMembership (m : ℕ) (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F)
    (u : Columns (genusFF K F) n → Place K F) : Prop :=
  (∀ j, tupleDivisor (rowTail u (.inl j)) ∈
    completeLinearSystem (mainClass m A (mainHead u) (cellHead u) j)) ∧
    ∀ i, tupleDivisor (rowTail u (.inr i)) ∈
      completeLinearSystem (cellClass C (mainHead u) (cellHead u) i)

theorem orderedPoints_mem (x : OrderedSupport m A C) : RowMembership m A C (orderedPoints x) := by
  simp only [RowMembership, mainHead_orderedPoints, cellHead_orderedPoints,
    rowTail_orderedPoints_inl, rowTail_orderedPoints_inr]
  exact ⟨fun j => (x.2.1 j).property, fun i => (x.2.2 i).property⟩

variable [IsAlgClosed K] [IsCurveOver K F]

/-- A tuple satisfying the row conditions gives a point of the ordered support. -/
theorem RowMembership.exists_orderedPoints (hs : (support m A C).Nonempty)
    {u : Columns (genusFF K F) n → Place K F} (h : RowMembership m A C u) :
    ∃ x : OrderedSupport m A C, orderedPoints x = u := by
  obtain ⟨hd, he⟩ := row_degrees_of_nonempty hs (mainHead u) (cellHead u)
  have ht : (mainHead u, cellHead u) ∈ support m A C :=
    ⟨fun j => ⟨hd j, (ell_pos_iff_completeLinearSystem_nonempty (mainHead u j) _).mpr
      ⟨_, h.1 j⟩⟩,
      fun i => ⟨he i, (ell_pos_iff_completeLinearSystem_nonempty (cellHead u i) _).mpr
        ⟨_, h.2 i⟩⟩⟩
  refine ⟨⟨⟨_, ht⟩, fun j => ⟨_, h.1 j⟩, fun i => ⟨_, h.2 i⟩⟩, ?_⟩
  funext c
  obtain ⟨s, a⟩ := c
  cases s <;> cases a using Fin.cases <;>
    simp only [orderedPoints, Fin.cons_zero, Fin.cons_succ, mainHead, cellHead, rowTail]

end AlgebraicCurve.Divisor.ThetaCycle
