/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionZeroDivisor
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCanonicalSystems
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds

/-! # A pencil of degree prime to the characteristic with one pole -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open LSpace

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] {p d : ℕ}

local notation "pole[" R "," d "]" => Finsupp.single R (d : ℤ)

private theorem section_fiber (R : Place K F) (hd : 0 < d)
    (α : LSpace pole[R,d]) (ha : evalAtPoint _ R α = 1) (a : K) :
    let E := divOf (α.val - algebraMap K F a) + pole[R,d]
    E.degree = (d : ℤ) ∧ ∀ P ∈ E.support, P.HasValue α.val a := by
  intro E
  let D := pole[R,d]
  have he : 0 ≤ D := Finsupp.single_nonneg.mpr (Int.natCast_nonneg d)
  let β : LSpace D := ⟨1, lSpace_mono he one_mem_lSpace_zero⟩
  have hβ : evalAtPoint D R β = 0 := by
    apply (evalAtPoint_zero_iff_pos R (α := β) one_ne_zero).mpr
    change 0 < (divOf (1 : F) + pole[R,d] : Divisor K F) R
    rw [add_apply, divOf_coeff, R.ord_one, zero_add, Finsupp.single_eq_same]
    exact Int.natCast_pos.mpr hd
  let γ := α - a • β
  have hγ : evalAtPoint D R γ ≠ 0 := by
    rw [show γ = α - a • β from rfl, map_sub, ha, map_smul, hβ, smul_zero, sub_zero]
    exact one_ne_zero
  have hval : γ.val = α.val - algebraMap K F a := by
    change α.val - a • (1 : F) = _
    rw [Algebra.smul_def, mul_one]
  obtain ⟨hn, hz⟩ := effective_coeff_of_eval_ne_zero hγ
  have hm : 0 ≤ E := by
    rw [show E = divOf γ.val + D from congrArg (fun z => divOf z + D) hval.symm]
    exact (effective_divOf_add_iff hn).mpr γ.property
  rw [hval] at hz
  refine ⟨?_, fun P hp => ?_⟩
  · unfold E
    rw [map_add, degree_divOf, zero_add, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one]
  · have hp' := lt_of_le_of_ne (show 0 ≤ E P from hm P) (Finsupp.mem_support_iff.mp hp).symm
    have hpr : P ≠ R := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hp hz
    unfold E at hp'
    rw [add_apply, Finsupp.single_eq_of_ne hpr, add_zero, divOf_coeff] at hp'
    exact (P.hasValue_iff_vanishesAt_sub _ _).mpr (P.vanishesAt_iff.mpr (.inr hp'))

variable [Algebra.EssFiniteType K F]

/-- A large pole of order congruent to one modulo p realizes all scalar
fibers as divisors of prime-to-p degree. Multiple zeros are allowed. -/
theorem exists_coprime_pencil (hp : p.Prime) (R : Place K F) :
    ∃ (d : ℕ) (f : F), p.Coprime d ∧ ∀ a : K,
      let E := divOf (f - algebraMap K F a) + pole[R,d]
      E.degree = (d : ℤ) ∧ ∀ P ∈ E.support, P.HasValue f a := by
  let d := p * (2 * genusFF K F) + 1
  let D := pole[R,d]
  have hd : 2 * genusFF K F < d := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.pos)
  have hD : degree D = (d : ℤ) := by
    unfold D
    rw [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  obtain ⟨W, hw⟩ := exists_isCanonicalClass R
  have hdrop : ell (D - pole[R,1]) < ell D := by
    have h₁ := hw.riemannRoch R D
    have h₂ := hw.riemannRoch R (D - pole[R,1])
    have h₃ : degree (D - pole[R,1]) = (d : ℤ) - 1 := by
      rw [map_sub, hD, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
        mul_one]
    have hz := ell_eq_zero_of_degree_neg (D := W - (D - pole[R,1]))
      (by rw [map_sub, hw.1, h₃]; omega)
    omega
  obtain ⟨α, ha⟩ := exists_evalAtPoint_one_of_drop D R hdrop
  exact ⟨d, α.val, (Nat.coprime_mul_left_add_right _ _ _).mpr (Nat.coprime_one_right _),
    section_fiber R (by omega) α ha⟩

end AlgebraicCurve.Divisor.ThetaCycle
