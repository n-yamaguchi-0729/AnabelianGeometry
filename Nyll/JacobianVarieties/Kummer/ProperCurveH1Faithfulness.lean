/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Divisors.Modulus.ClosedPointCartier
public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.JacobianVarieties.Kummer.FixedPointFreeTrace
public import Nyll.JacobianVarieties.Kummer.ProperCurveCohomologyTrace

/-!
# Faithfulness on rational H¹ in genus at least two

For a nonidentity endomorphism the fixed scheme is a finite effective
Cartier divisor. Its nonnegative degree rules out the trace of the identity
on H¹, since the Euler characteristic is negative.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve NeronModelInfra
open EtaleCohomology.Classical

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  (M : CurveModel K F)

/-- A nonidentity endomorphism meets the diagonal in a Cartier divisor. -/
theorem diagonalIdeal_comap_graphOver_isInvertible_of_ne_id
    (v : M.C ⟶ M.C) (hv : v ≫ M.toBase = M.toBase) (hne : v ≠ 𝟙 M.C) :
    ((graphOver M.toBase (𝟙 M.C) (Category.id_comp M.toBase)).ker.comap
      (graphOver M.toBase v hv)).IsInvertible := by
  let i := equalizer.ι v (𝟙 M.C)
  have : IsClosedImmersion i := equalizer_graphOver_isClosedImmersion M.toBase v hv
  rw [diagonalIdeal_comap_graphOver_eq_equalizer_ker]
  apply Modulus.isInvertible_of_finite_support M.toBase
  change (i.ker.support : Set M.C).Finite
  rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
  let U : M.C.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hu : (U : Set M.C).Nonempty := by
    by_contra h
    have : Surjective i := ⟨fun x => by
      by_contra hx
      exact h ⟨x, hx⟩⟩
    have : IsIso i := isIso_of_isClosedImmersion_of_surjective i
    exact hne ((cancel_epi i).mp (equalizer.condition v (𝟙 M.C)))
  have hfin := finite_compl_of_isOpen M.toBase U hu
  change Set.Finite ((Set.range i)ᶜ)ᶜ at hfin
  rwa [compl_compl] at hfin

variable [IsAlgClosed K] [IsCurveOver K F]

/-- Rational degree-one cohomology detects the identity endomorphism of
a smooth proper curve of genus at least two. -/
theorem endomorphism_eq_id_of_rationalH1Pullback_eq_one
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    (hg : 2 ≤ genusFF K F) (v : M.C ⟶ M.C) (hv : v ≫ M.toBase = M.toBase)
    (h₁ : rationalEllAdicCohomologyPullback ℓ v 1 = 1) : v = 𝟙 M.C := by
  by_contra hne
  let : Algebra K M.C.functionField := (baseToFunctionField M.toBase).toAlgebra
  have : IsCurveOver K M.C.functionField :=
    (literalCurveModel_functionField_properties M.toBase).1
  let N := literalCurveModel M.toBase
  let I := (graphOver M.toBase (𝟙 M.C) (Category.id_comp M.toBase)).ker.comap
    (graphOver M.toBase v hv)
  have hI : I.IsInvertible := M.diagonalIdeal_comap_graphOver_isInvertible_of_ne_id v hv hne
  let D := N.cartierModulus I hI
  have hd : 0 ≤ D.degree :=
    Divisor.degree_nonneg_of_nonneg (D := D.toDivisor) fun w => Int.natCast_nonneg (D w)
  have : FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 0) :=
    finiteDimensional_rationalEllAdicH0 M.C ℓ
  have : FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 1) :=
    M.finiteDimensional_rationalEllAdicH1 ℓ hℓ
  have h₂ := M.rationalH2_trace_eq_one_of_rationalH1Pullback_eq_one ℓ hℓ
    (show 0 < genusFF K F by omega) v h₁
  have ht := lefschetz_trace_formula M.toBase ℓ hℓ v hv hI
  dsimp only at ht
  rw [rationalEllAdicCohomologyPullback_zero, LinearMap.trace_one,
    finrank_rationalEllAdicH0, Nat.cast_one, h₁, LinearMap.trace_one,
    M.finrank_rationalEllAdicH1_eq_two_mul_genusFF ℓ hℓ, h₂] at ht
  have he : D.degree = 1 - ((2 * genusFF K F : ℕ) : ℤ) + 1 := by
    apply Int.cast_injective (α := ℚ_[ℓ])
    rw [Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast]
    exact ht
  omega

end AlgebraicCurve.CurveModel
