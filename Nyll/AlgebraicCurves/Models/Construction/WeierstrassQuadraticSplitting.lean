/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassFunctionFieldCoordinate

/-! # The quadratic Weierstrass function field as a splitting field -/

@[expose] public section

noncomputable section

open Polynomial

namespace WeierstrassCurve

universe u

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The coordinate equation becomes an irreducible quadratic over the rational line. -/
theorem irreducible_affineBranchCubic_quadratic (W : WeierstrassCurve k)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    Irreducible (X ^ 2 - C (algebraMap k[X] (RatFunc k) W.affineBranchCubic.toPoly)) := by
  have hf : W.toAffine.polynomial = X ^ 2 - C W.affineBranchCubic.toPoly := by
    simp only [Affine.polynomial, affineBranchCubic, Cubic.toPoly, h₁, h₃, map_zero, zero_mul,
      add_zero, map_one, one_mul]
  have hi := Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)
    (Affine.monic_polynomial (W := W.toAffine))
  simpa only [hf, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    using hi.mp (Affine.irreducible_polynomial (W := W.toAffine))

/-- The original Weierstrass fraction field splits its horizontal quadratic equation. -/
theorem isSplittingField_affineBranchCubic_quadratic (W : WeierstrassCurve k)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    let _ : Algebra (RatFunc k) W.toAffine.FunctionField := W.toAffine.rationalFunctionFieldAlgebra
    IsSplittingField (RatFunc k) W.toAffine.FunctionField
      (X ^ 2 - C (algebraMap k[X] (RatFunc k) W.affineBranchCubic.toPoly)) := by
  intro hAlg
  let F := W.toAffine.FunctionField
  let L := RatFunc k
  let f := algebraMap k[X] L W.affineBranchCubic.toPoly
  let y := W.toAffine.functionFieldY
  let q : L[X] := X ^ 2 - C f
  have hq : Irreducible q := W.irreducible_affineBranchCubic_quadratic h₁ h₃
  have hdeg : Module.finrank L F = 2 := W.affineFunctionField_finrank_ratFunc
  let _ : FiniteDimensional L F := Module.finite_of_finrank_pos (by rw [hdeg]; decide)
  have hy : y ^ 2 = algebraMap L F f := W.affineFunctionFieldY_sq h₁ h₃
  have hyq : aeval y q = 0 := by
    rw [show q = X ^ 2 - C f from rfl, map_sub, aeval_X_pow, aeval_C, hy, sub_self]
  let E := IntermediateField.adjoin L ({y} : Set F)
  have hmin : minpoly L y = q :=
    (minpoly.eq_of_irreducible_of_monic hq hyq (monic_X_pow_sub_C f (by decide : 2 ≠ 0))).symm
  have hE : Module.finrank L E = 2 := by
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite L y), hmin]
    exact natDegree_X_pow_sub_C f
  have hTower := Module.finrank_mul_finrank L E F
  rw [hE, hdeg] at hTower
  have htop : E = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp (by omega)
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hζ : IsPrimitiveRoot (-1 : F) 2 :=
    @IsPrimitiveRoot.neg_one F _ 0 _ (CharP.ofCharZero F) (by decide)
  constructor
  · change (q.map (algebraMap L F)).Splits
    rw [show q = X ^ 2 - C f from rfl, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ hy
  · rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← htop]
    change E.toSubalgebra ≤ _
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite L y)]
    apply Algebra.adjoin_mono
    exact Set.singleton_subset_iff.mpr (mem_rootSet.mpr ⟨hq.ne_zero, hyq⟩)

end WeierstrassCurve
