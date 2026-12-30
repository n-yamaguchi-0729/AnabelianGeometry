/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Rational.Differentials
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Differentials.CanonicalLocalResidueDataKResDifferentialCoeffDMulPowInvEqZero
public import Nyll.AlgebraicCurves.Places.Rational.Infinity

public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Differentials.Local.Order
import Mathlib.RingTheory.Derivation.Basic

/-! # Vanishing of residues in the reciprocal coordinate -/

@[expose] public section

namespace AlgebraicCurve

open Place.CanonicalLocalResidueDataK in
/-- In a rational parameter t the polynomial differentials in 1/t have no residue.
This works in positive characteristic even when there is no polynomial primitive. -/
theorem Place.localResidue_inv_pow_mul_D_inv {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasCanonicalLocalResidueKStar K F] (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]] (hv : v.IsRational)
    (regular : ∀ a : F, a ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F a) ∈ v.toValuationSubring)
    {t : F} (ht : v.ord t = 1) (n : ℕ) :
    v.localResidue (t⁻¹ ^ n * v.differentialCoeff (KaehlerDifferential.D K F t⁻¹)) = 0 := by
  have hz : v.localResidue (v.differentialCoeff (KaehlerDifferential.D K F t) *
      (t ^ (n + 1 + 1))⁻¹) = 0 :=
    res_differentialCoeff_D_mul_pow_inv_eq_zero_of_surjective_algebraMap
      v hv regular (HasCanonicalLocalResidueKStar.dataKStar v) ht (n := n + 1) (by omega)
  rw [Derivation.leibniz_inv, v.differentialCoeff_smul]
  have scale (b : F) : t⁻¹ ^ n * (-(t⁻¹ ^ 2) * b) = -(b * (t ^ (n + 1 + 1))⁻¹) := by
    rw [← inv_pow t (n + 1 + 1), pow_succ t⁻¹ (n + 1), pow_succ t⁻¹ n]
    ring
  rw [scale, map_neg, hz, neg_zero]

namespace RationalFunctionField

theorem trace_localResidue_placeInfty_X_pow_eq_zero
    (K : Type*) [Field K] [PerfectField K] [DecidableEq (RatFunc K)]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K (RatFunc K)]
    [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates]
    [Nontrivial Ω[(RatFunc K)⁄K]]
    (n : ℕ) :
    Algebra.trace K (AlgebraicCurve.RationalFunctionField.placeInfty K).ResidueField
        ((AlgebraicCurve.RationalFunctionField.placeInfty K).localResidue
          ((RatFunc.X : RatFunc K) ^ n
            * (AlgebraicCurve.RationalFunctionField.placeInfty K).differentialCoeff
                (KaehlerDifferential.D K (RatFunc K) (RatFunc.X : RatFunc K)))) = 0 := by
  have ht : (placeInfty K).ord (RatFunc.X : RatFunc K)⁻¹ = 1 := by
    rw [Place.ord_inv, ord_placeInfty_X, neg_neg]
  have hz := (placeInfty K).localResidue_inv_pow_mul_D_inv
    ((placeInfty K).isRational_iff_deg_eq_one.mpr (deg_placeInfty K))
    (fun _ h => differentialCoeff_D_mem (placeInfty K) h) ht n
  rw [inv_inv] at hz
  rw [hz, map_zero]

end RationalFunctionField

end AlgebraicCurve
