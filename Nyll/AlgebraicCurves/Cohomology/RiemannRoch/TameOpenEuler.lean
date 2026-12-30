/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.OpenBoundary
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.TwoMulGenusFFSubTwoEqSeparable

/-!
# Open Euler characteristic for tame covers in arbitrary characteristic

The existing tame Riemann--Hurwitz theorem only needs invertible actual ramification
indices. The boundary divisor calculation cancels their contribution exactly, without using
characteristic zero.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace AlgebraicCurve

/-- The actual boundary-corrected Euler characteristic multiplies by the degree for
a finite separable extension tame at every place and unramified off the boundary. -/
theorem two_mul_genus_add_boundary_sub_two_eq_of_tame
    {K F E : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [IsCurveOver K E] [Algebra.EssFiniteType K E]
    (φ : F →ₐ[K] E) (hφ : φ.toRingHom.IsIntegral)
    (hfin : FiniteAlong K φ) (hsep : SeparableAlong K φ)
    (hF : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (S : Finset (Place K F))
    (hunramified : ∀ w : Place K E, w.restrictAlong φ hφ ∉ S →
      Place.ramificationIndexAlong φ w = 1)
    (htame : ∀ w : Place K E, IsUnit ((Place.ramificationIndexAlong φ w : ℕ) : K)) :
    2 * (genusFF K E : ℤ) + (boundaryAbove φ hφ S).card - 2 =
      (finrankAlong K φ : ℤ) * (2 * (genusFF K F : ℤ) + S.card - 2) := by
  classical
  let : Algebra F E := algebraAlong φ
  have : IsScalarTower K F E := isScalarTower_along φ
  have : Algebra.IsIntegral F E := isIntegral_along φ hφ
  have : FiniteDimensional F E := hfin
  have : Algebra.IsSeparable F E := hsep
  have hram (w : Place K E) : ((w.ramificationIndex F : ℕ) : K) ≠ 0 :=
    (htame w).ne_zero
  have hrh := two_mul_genusFF_sub_two_eq_of_isSeparable_of_tame hF hram
  let T := boundaryAbove φ hφ S
  have hsupp : Function.support
      (fun w : Place K E => (Place.ramificationIndexAlong φ w : ℤ) - 1) ⊆ T := by
    intro w hw
    by_contra hn
    have hnot : w.restrictAlong φ hφ ∉ S := by
      intro h
      exact hn ((mem_boundaryAbove_iff φ hφ S w).mpr h)
    exact hw (by
      change (Place.ramificationIndexAlong φ w : ℤ) - 1 = 0
      rw [hunramified w hnot, Nat.cast_one, sub_self])
  have hsum :
      (∑ᶠ w : Place K E, ((Place.ramificationIndexAlong φ w : ℤ) - 1)) =
        (S.card : ℤ) * finrankAlong K φ - T.card := by
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_sub_distrib,
      sum_boundaryAbove_ramification φ hφ hfin hsep S]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrh' : 2 * (genusFF K E : ℤ) - 2 =
      (finrankAlong K φ : ℤ) * (2 * (genusFF K F : ℤ) - 2) +
        ∑ᶠ w : Place K E, ((Place.ramificationIndexAlong φ w : ℤ) - 1) := by
    simpa only [finrankAlong, Place.ramificationIndexAlong, mul_comm] using hrh
  rw [hsum] at hrh'
  dsimp only [T] at hrh'
  nlinarith [hrh']

end AlgebraicCurve
