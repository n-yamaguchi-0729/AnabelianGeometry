/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosedCurve
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosed
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncFiniteDimensionalLSpaceZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncPlaceRatFuncTower
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncStichtenothGenusExistsRatFuncTower
public import Nyll.AlgebraicCurves.Cohomology.WeilDualityAdelicFunctionFieldRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusEqGenusFF
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.DegreeCanonicalDivisorEq
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch

/-! # The nonspecial range of the dimension formula -/

public section

namespace AlgebraicCurve


theorem ell_of_canonical_formula {k F : Type*} [Field k] [Field F] [Algebra k F]
    [IsCurveOver k F] {g : ℕ} {C : Divisor k F}
    (formula : ∀ D : Divisor k F, (ell D : ℤ) - ell (C - D) = Divisor.degree D + 1 - g)
    (D : Divisor k F) (large : 2 * (g : ℤ) - 1 ≤ D.degree) :
    (ell D : ℤ) = D.degree + 1 - g := by
  have vanishes : ell (C - D) = 0 := by
    apply ell_eq_zero_of_degree_neg
    have base := formula 0
    have top := formula C
    rw [map_zero, sub_zero] at base
    rw [sub_self] at top
    rw [map_sub]
    omega
  simpa only [vanishes, Nat.cast_zero, sub_zero] using formula D

theorem ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable
    (k : Type*) [Field k] [IsAlgClosed k] {F : Type*} [Field F] [Algebra k F]
    (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set F)) F)
    (D : Divisor k F) (hD : 2 * (genusFF k F : ℤ) - 1 ≤ D.degree) :
    (ell D : ℤ) = D.degree + 1 - (genusFF k F : ℤ) := by
  have : IsCurveOver k F := isCurveOver_of_transcendental hx hfin hsep
  have : Algebra.EssFiniteType k F :=
    essFiniteType_of_transcendental_of_finiteDimensional hx hfin
  obtain ⟨_, formula⟩ := exists_canonicalDivisor_genusFF_riemannRoch k F
  exact ell_of_canonical_formula formula D hD

end AlgebraicCurve
