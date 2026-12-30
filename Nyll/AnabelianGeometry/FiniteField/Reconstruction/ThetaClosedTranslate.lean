/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaPic0ClosedSum
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelFiberTest

/-! # Moving one point with arbitrary integral multiplicity off theta -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] {D : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- Membership in theta is membership in the image of the degree genus-minus-one
Abel sum, written using the degree-zero coordinates at the base point. -/
theorem onTheta_iff_pic0_sum (p : Place K F) (hg : 1 ≤ genusFF K F)
    (hd : D.degree = (genusFF K F : ℤ) - 1) :
    OnTheta D ↔ ∃ t : Fin (genusFF K F - 1) → Place K F,
      ∑ i, Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p) (t i) =
        basedClass p D := by
  have he (t : Fin (genusFF K F - 1) → Place K F) :
      ∑ i, Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p) (t i) =
        basedClass p (tupleDivisor t) := by
    rw [tupleDivisor, map_sum]
    rfl
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h.presentations_nonempty p
    exact ⟨t, (he t).trans ((tuple_mem_iff_basedClass p hg hd t).mp ht)⟩
  · rintro ⟨t, ht⟩
    exact ⟨hd, (ell_pos_iff_completeLinearSystem_nonempty p D).mpr
      ⟨_, (tuple_mem_iff_basedClass p hg hd t).mpr ((he t).symm.trans ht)⟩⟩

variable [Algebra.EssFiniteType K F]

/-- The multiplicity may vanish in the field. Only properness of the
Abel image is used to pass from one avoiding point to general points. -/
theorem eventually_not_onTheta_add_point (p : Place K F) (m : ℤ) {R : Place K F}
    (hn : ¬ OnTheta (D + m • pt[R])) : ∀ᶠ P in cofinite, ¬ OnTheta (D + m • pt[P]) := by
  apply not_frequently.mp
  intro h
  obtain ⟨Q, hQ⟩ := h.exists
  have hd (P : Place K F) : degree (D + m • pt[P]) = (genusFF K F : ℤ) - 1 := by
    simpa only [map_add, map_zsmul, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]
      using hQ.1
  have hg : 1 ≤ genusFF K F := by
    obtain ⟨E, he⟩ := (ell_pos_iff_completeLinearSystem_nonempty p _).mp hQ.2
    have h₁ := (degree_of_mem_completeLinearSystem he).trans hQ.1
    have h₂ := degree_nonneg_of_nonneg he.1
    omega
  have he (P : Place K F) : OnTheta (D + m • pt[P]) ↔
      ∃ t : Fin (genusFF K F - 1) → Place K F,
        ∑ i, Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p) (t i) =
          basedClass p D + m • Pic0.placeDifference p
            (IsCurveOver.deg_eq_one_of_isAlgClosed p) P := by
    rw [onTheta_iff_pic0_sum p hg (hd P), map_add, map_zsmul]
    exact Iff.rfl
  apply hn
  exact (he R).mpr (pic0_sum_of_frequently p (basedClass p D) m _ (h.mono fun P hP =>
    (he P).mp hP) R)

end AlgebraicCurve.Divisor.ThetaCycle
