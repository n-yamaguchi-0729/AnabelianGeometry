/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelRows
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaOrderedSupport

/-! # Degrees and pointed divisor classes in the cyclic Abel map -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] {n m : ℕ}
  {A : Fin 3 → Divisor K F} {C : Cells n → Divisor K F}

/-- The class of a divisor after subtracting its degree at a base point. -/
noncomputable def basedClass (p : Place K F) : Divisor K F →+ Pic0 K F :=
  (Pic0.pointedClass p (IsCurveOver.deg_eq_one_of_isAlgClosed p)).comp
    (QuotientAddGroup.mk' principal)

/-- The output of the cyclic Abel map is expressed in pointed divisor classes. -/
noncomputable def abelOutput (p : Place K F) (A : Fin 3 → Divisor K F)
    (C : Cells n → Divisor K F) : Rows n → Pic0 K F :=
  Sum.elim (basedClass p ∘ A) (basedClass p ∘ C)

/-- For divisors of equal degree equality of pointed classes detects linear equivalence. -/
theorem basedClass_eq_iff (p : Place K F) {D E : Divisor K F} (h : D.degree = E.degree) :
    basedClass p D = basedClass p E ↔ IsPrincipal (D - E) := by
  rw [← sub_eq_zero, ← map_sub]
  have hp := IsCurveOver.deg_eq_one_of_isAlgClosed p
  change Pic0.pointedClass p hp (H1Gm.mk (D - E)) = 0 ↔ _
  rw [Pic0.pointedClass_eq_zero_iff, H1Gm.degree_mk, map_sub, h, sub_self,
    Finsupp.single_zero, show H1Gm.mk (0 : Divisor K F) = 0 from
      map_zero (QuotientAddGroup.mk' principal)]
  exact (QuotientAddGroup.eq_zero_iff _).trans mem_principal

/-- A nonempty fiber fixes the degrees of all the forced theta classes,
independently of the candidate tuple of points. -/
theorem row_degrees_of_nonempty (hs : (support m A C).Nonempty)
    (P : Fin 3 → Place K F) (Z : Cells n → Place K F) :
    (∀ j, degree (mainClass m A P Z j) = (genusFF K F : ℤ) - 1) ∧
      ∀ i, degree (cellClass C P Z i) = (genusFF K F : ℤ) - 1 := by
  obtain ⟨⟨Q, Y⟩, hx, ht⟩ := hs
  constructor
  · intro j
    refine Eq.trans ?_ (hx j).1
    simp only [mainClass, auxiliarySum, map_sub, map_add, map_nsmul, map_sum,
      degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]
  · intro i
    refine Eq.trans ?_ (ht i).1
    simp only [cellClass, map_sub, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]

/-- A degree genus-minus-one effective representative can only occur in positive genus. -/
theorem genus_pos_of_nonempty (hs : (support m A C).Nonempty) : 1 ≤ genusFF K F := by
  obtain ⟨⟨P, Z⟩, hx, -⟩ := hs
  obtain ⟨E, he⟩ := (ell_pos_iff_completeLinearSystem_nonempty (P 0) _).mp (hx 0).2
  have h := (degree_of_mem_completeLinearSystem he).trans (hx 0).1
  have h' := degree_nonneg_of_nonneg he.1
  omega

/-- Row membership can be tested by equality of the corresponding pointed classes. -/
theorem tuple_mem_iff_basedClass (p : Place K F) (hg : 1 ≤ genusFF K F)
    {D : Divisor K F} (hd : D.degree = (genusFF K F : ℤ) - 1)
    (t : Fin (genusFF K F - 1) → Place K F) :
    tupleDivisor t ∈ completeLinearSystem D ↔ basedClass p (tupleDivisor t) = basedClass p D := by
  have he : (tupleDivisor t).degree = D.degree := by
    rw [hd, show (tupleDivisor t).degree = ((genusFF K F - 1 : ℕ) : ℤ) from
      degree_sum_geometric_points t]
    omega
  rw [basedClass_eq_iff p he]
  exact ⟨fun h => h.2, fun h => ⟨tupleDivisor_nonneg t, h⟩⟩

end AlgebraicCurve.Divisor.ThetaCycle
