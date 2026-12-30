module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Models.Rational.RationalConfigurationChosenPlaceLiteral
public import Nyll.AlgebraicCurves.FunctionFields.Constants.RatFuncConstantExtensionOrders
public import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues
public import Nyll.JacobianVarieties.Kummer.NormalizedCyclicKummerUnit

/-!
# The normalized cyclic unit on the original configuration

The full geometric divisor is the zero cusp minus the pole cusp. The original
arithmetic place at the reference puncture specializes the same coordinate to
one. These are the inputs for the arithmetic reference character construction.
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open scoped RatFunc

attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra Polynomial.algebra

namespace AnabelianGeometry.WeightFiltration

/-- The geometric orders and reference value of the literal normalized coordinate. -/
theorem rationalConfiguration_standardCyclicUnit_conditions
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    [Algebra.IsAlgebraic k κ] [Algebra.IsSeparable k κ]
    (s : Finset (Projectivization k (k × k))) (a b c : s)
    (ha : (rationalConfigurationBoundaryPlace k κ s a).val =
      RationalFunctionField.placeOfPoint κ 0)
    (hb : (rationalConfigurationBoundaryPlace k κ s b).val =
      RationalFunctionField.placeInfty κ)
    (hc : c.val.rep.2 ≠ 0) (hc₁ : c.val.rep.1 / c.val.rep.2 = 1)
    (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (hu : (u.val : RatFunc k) = RatFunc.X) :
    (∀ P : Place κ (RatFunc κ),
      P.ord (algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k)) =
        (if P = (rationalConfigurationBoundaryPlace k κ s a).val then 1 else 0) -
          (if P = (rationalConfigurationBoundaryPlace k κ s b).val then 1 else 0)) ∧
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s
      (rationalConfigurationBoundaryPlace k κ s c)).choose
    V.evalAt (u.val : RatFunc k) = 1 := by
  constructor
  · intro P
    rw [hu, AnabelianGeometry.KummerTheory.ratFunc_constantExtension_map_X, ha, hb]
    have hX0 : algebraMap (Polynomial κ) (RatFunc κ)
        (Polynomial.X - Polynomial.C 0) = RatFunc.X := by
      rw [Polynomial.C_0, sub_zero, RatFunc.algebraMap_X]
    rw [← hX0, RationalFunctionField.ord_X_sub_C, add_apply]
    simp only [Finsupp.single_apply]
    split_ifs <;> norm_num
  · intro V
    have hV : V.IsRational :=
      (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s
        (rationalConfigurationBoundaryPlace k κ s c)).choose_spec.1
    have hplace := rationalConfiguration_chosen_arithmeticPlace_eq_literal k κ s c
    have hvalue : V.HasValue (u.val : RatFunc k) 1 := by
      change ((rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s
        (rationalConfigurationBoundaryPlace k κ s c)).choose).HasValue (u.val : RatFunc k) 1
      rw [hplace, hu]
      have h := literalRationalPuncturePlace_hasValue_X k c.val.rep c.val.rep_ne_zero hc
      rw [RatFunc.algebraMap_X, hc₁] at h
      exact h
    have hording := hvalue.ord_eq_zero one_ne_zero
    exact (V.hasValue_evalAt_of_ord_nonneg hV _ u.val.ne_zero hording.ge).unique hvalue

end AnabelianGeometry.WeightFiltration
