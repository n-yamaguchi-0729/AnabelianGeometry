/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Rational.RationalConfigurationBoundaryPlaceOrders
public import Nyll.AlgebraicCurves.Models.Rational.RationalConfigurationFiniteExtensionValues
public import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues
public import Nyll.JacobianVarieties.Kummer.PlaceOrdZeroKummerCover
public import Nyll.AnabelianGeometry.KummerTheory.NormalizedAffineComplementKummerUnit

/-!
# Literal complement values at the chosen arithmetic cusp

The place in the actual normalization-prime specialization has exactly the
usual finite affine label of that cusp. Evaluating the unchanged function
there gives the literal Kummer scalar in the base field.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open AlgebraicCurve.RationalFunctionField
open AnabelianGeometry.KummerTheory
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

variable (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ]
  (s : Finset (Projectivization k (k × k)))

private theorem chosenArithmeticPlace_eq_literal (c : s) :
    (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s
      (rationalConfigurationBoundaryPlace k κ s c)).choose =
        literalRationalPuncturePlace k c.val.rep c.val.rep_ne_zero := by
  let h := rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s
    (rationalConfigurationBoundaryPlace k κ s c)
  let V := h.choose
  have hord (z : RatFunc k) : V.ord z =
      (literalRationalPuncturePlace k c.val.rep c.val.rep_ne_zero).ord z :=
    (h.choose_spec.2 z).symm.trans (rationalConfigurationBoundaryPlace_coefficient_orders k κ s c z)
  apply Place.ext
  ext z
  rcases eq_or_ne z 0 with rfl | hz
  · exact iff_of_true (zero_mem _) (zero_mem _)
  · rw [V.mem_iff_ord_nonneg hz,
      (literalRationalPuncturePlace k c.val.rep c.val.rep_ne_zero).mem_iff_ord_nonneg hz, hord]

/-- Evaluate the normalized complement at the same arithmetic place used by
the original decomposition and specialization. -/
theorem rationalConfiguration_chosenCusp_affineComplement_hasValue
    (b : kˣ) (c : s) (hc : c.val.rep.2 ≠ 0) :
    let p := rationalConfigurationBoundaryPlace k κ s c
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    V.HasValue (affineComplementCoordinate b) (1 - (c.val.rep.1 / c.val.rep.2) / (b : k)) := by
  dsimp only
  rw [chosenArithmeticPlace_eq_literal k κ s c,
    literalRationalPuncturePlace_eq_placeOfPoint k c.val.rep c.val.rep_ne_zero hc]
  exact affineComplementCoordinate_hasValue b _

/-- The order-zero value used by the actual Kummer specialization is the
usual normalized complement scalar, as an element of the original base field. -/
theorem rationalConfiguration_chosenCusp_affineComplement_ordZeroValue
    (b : kˣ) (c : s) (hc : c.val.rep.2 ≠ 0) (u : (RatFunc k)ˣ)
    (hcoord : (u : RatFunc k) = affineComplementCoordinate b) :
    let p := rationalConfigurationBoundaryPlace k κ s c
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    let hV : V.IsRational :=
      (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose_spec.1
    ∀ hu : V.ord (u : RatFunc k) = 0,
      (V.ordZeroValue hV u hu : k) = 1 - (c.val.rep.1 / c.val.rep.2) / (b : k) := by
  intro p V hV hu
  have hval := rationalConfiguration_chosenCusp_affineComplement_hasValue k κ s b c hc
  change V.HasValue (affineComplementCoordinate b) _ at hval
  have hactual := V.hasValue_evalAt_of_ord_nonneg hV (u : RatFunc k) u.ne_zero hu.ge
  rw [hcoord] at hactual
  change V.evalAt (u : RatFunc k) = _
  rw [hcoord]
  exact hactual.unique hval

end AnabelianGeometry.WeightFiltration
