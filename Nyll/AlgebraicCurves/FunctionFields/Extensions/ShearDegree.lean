/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.BasisShear
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Uniform relative degree for polynomial shears -/

public section

namespace AlgebraicCurve

open IntermediateField Module

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] {d : ℕ}

/-- For every shear, keep the sheared coordinate among the
coefficients and project to the second coordinate. The degree
of this projection is independent of the exponent. -/
theorem shear_degree {t : K} {x : Fin (d + 1) → K}
    (h : IsTranscendenceBasis k (Fin.cons t x : Fin (d + 2) → K)) (n : ℕ) :
    ∃ F : IntermediateField k K, Algebra.trdeg k F ≤ ↑(d + 1) ∧
      t - x 0 ^ n ∈ F ∧ Transcendental k (t - x 0 ^ n) ∧
      FiniteDimensional F⟮x 0⟯ K ∧
      finrank F⟮x 0⟯ K = finrank (adjoin k (insert t (Set.range x))) K := by
  let R := adjoin k (insert t (Set.range x))
  have ha : Algebra.IsAlgebraic R K := by
    have hh := h.isAlgebraic_field
    rw [Fin.range_cons] at hh
    exact hh
  have : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_comp k R K
  have hf : FiniteDimensional R K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let F := adjoin k (insert (t - x 0 ^ n) (Set.range (Fin.tail x)))
  have ht := (basis_sub_pow h n).1.transcendental 0
  have hd : Algebra.trdeg k F ≤ ↑(d + 1) := by
    have h' := trdeg_adjoin_fin_le k
      (Fin.cons (t - x 0 ^ n) (Fin.tail x) : Fin (d + 1) → K)
    rwa [Fin.range_cons] at h'
  refine ⟨F, hd, subset_adjoin _ _ (Or.inl rfl), ht, ?_⟩
  change FiniteDimensional ((F⟮x 0⟯).restrictScalars k) K ∧
    finrank ((F⟮x 0⟯).restrictScalars k) K = finrank R K
  rw [show (F⟮x 0⟯).restrictScalars k = R from adjoin_sub_pow k t x n]
  exact ⟨hf, rfl⟩

end AlgebraicCurve
