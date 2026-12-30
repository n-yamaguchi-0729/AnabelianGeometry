/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelPoints

/-! # The ordered support is the point fiber of the integral Abel map -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] {n m : ℕ}
  {A : Fin 3 → Divisor K F} {C : Cells n → Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- The integral linear combination of the Abel point coordinates in each row. -/
noncomputable def abelValue (m : ℕ) (p : Place K F)
    (u : Columns (genusFF K F) n → Place K F) (s : Rows n) : Pic0 K F :=
  ∑ c, coefficients (genusFF K F) n m s c •
    Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p) (u c)

private theorem abelValue_eq (m : ℕ) (p : Place K F)
    (u : Columns (genusFF K F) n → Place K F) (s : Rows n) :
    abelValue m p u s =
      basedClass p (rowCombination (genusFF K F) n m (fun c => pt[u c]) s) := by
  rw [map_rowCombination, rowCombination_eq_sum]
  rfl

private theorem main_eq_iff {B : Type*} [AddCommGroup B] (x a p q d : B) :
    x = a - p + q - d ↔ x + p - q + d = a := by
  rw [eq_sub_iff_add_eq, ← sub_eq_iff_eq_add, eq_sub_iff_add_eq,
    show x + d - q + p = x + p - q + d by abel]

private theorem cell_eq_iff {B : Type*} [AddCommGroup B] (x c p z : B) :
    x = c - p - z ↔ x + p + z = c := by
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_right_comm]

/-- In a nonempty fiber every tuple is tested by the same integral matrix. -/
theorem rowMembership_iff_abelValue (p : Place K F) (hs : (support m A C).Nonempty)
    (u : Columns (genusFF K F) n → Place K F) :
    RowMembership m A C u ↔ abelValue m p u = abelOutput p A C := by
  obtain ⟨hd, he⟩ := row_degrees_of_nonempty hs (mainHead u) (cellHead u)
  have hg := genus_pos_of_nonempty hs
  rw [RowMembership, funext_iff, Sum.forall]
  apply and_congr
  · apply forall_congr'
    intro j
    rw [tuple_mem_iff_basedClass p hg (hd j), abelValue_eq]
    change _ = basedClass p (A j - pt[mainHead u j] + pt[mainHead u (j + 1)] -
        m • auxiliarySum (cellHead u) j) ↔
      basedClass p (tupleDivisor (rowTail u (.inl j)) + pt[mainHead u j] -
        pt[mainHead u (j + 1)] + m • auxiliarySum (cellHead u) j) = basedClass p (A j)
    simp only [map_add, map_sub]
    exact main_eq_iff _ _ _ _ _
  · apply forall_congr'
    intro i
    rw [tuple_mem_iff_basedClass p hg (he i), abelValue_eq]
    change _ = basedClass p (C i - pt[mainHead u i.1] - pt[cellHead u i]) ↔
      basedClass p (tupleDivisor (rowTail u (.inr i)) + pt[mainHead u i.1] +
        pt[cellHead u i]) = basedClass p (C i)
    simp only [map_add, map_sub]
    exact cell_eq_iff _ _ _ _

/-- The actual point fiber of the linear combination of Abel maps. -/
abbrev AbelFiber (m : ℕ) (p : Place K F) (A : Fin 3 → Divisor K F)
    (C : Cells n → Divisor K F) :=
  {u : Columns (genusFF K F) n → Place K F // abelValue m p u = abelOutput p A C}

/-- The correspondence is a bijection on points, with every ordering retained. -/
noncomputable def orderedSupportEquivAbelFiber (p : Place K F) (hs : (support m A C).Nonempty) :
    OrderedSupport m A C ≃ AbelFiber m p A C :=
  Equiv.ofBijective
    (fun x => ⟨orderedPoints x,
      (rowMembership_iff_abelValue p hs _).mp (orderedPoints_mem x)⟩)
    ⟨fun _ _ h => orderedPoints_injective (congrArg Subtype.val h), by
      rintro ⟨u, h⟩
      obtain ⟨x, hx⟩ := ((rowMembership_iff_abelValue p hs u).mpr h).exists_orderedPoints hs
      exact ⟨x, Subtype.ext hx⟩⟩

theorem orderedSupportEquivAbelFiber_apply (p : Place K F)
    (hs : (support m A C).Nonempty) (x : OrderedSupport m A C) :
    (orderedSupportEquivAbelFiber p hs x).val = orderedPoints x := rfl

end AlgebraicCurve.Divisor.ThetaCycle
