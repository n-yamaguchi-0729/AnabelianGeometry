/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Tactic.LinearCombination
public import StacksFrontier.RingTheory.Smooth.NilpotentLiftQuotient

/-! # Smoothness of a quadratic cover with squarefree branch polynomial -/

public section

open Polynomial

namespace Algebra

universe u

/-- In characteristic different from two, `y² = f(x)` is smooth over the
coefficient field if the branch polynomial `f` is separable. -/
theorem smooth_adjoinRoot_X_sq_sub_C_of_separable
    {K : Type u} [Field K] (h₂ : (2 : K) ≠ 0) (f : K[X]) (hf : f.Separable) :
    Smooth K (AdjoinRoot ((X : K[X][X]) ^ 2 - C f)) := by
  let P := K[X][X]
  let q : P := X ^ 2 - C f
  let relation : Fin 1 → P := fun _ => q
  have hrange : Set.range relation = ({q} : Set P) := Set.range_const
  let I : Ideal P := Ideal.span (Set.range relation)
  let Q := P ⧸ I
  let : Algebra K Q := inferInstanceAs (Algebra K (P ⧸ I))
  let red : P →ₐ[P] Q := Algebra.ofId P Q
  let y : Q := red X
  have hq : red q = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
  have hy : y ^ 2 = red (C f) := by
    apply sub_eq_zero.mp
    rw [← map_pow, ← map_sub]
    exact hq
  let dx : Derivation K P P :=
    PolynomialModule.equivPolynomialSelf.compDer (Polynomial.derivative' (R := K)).mapCoeffs
  let dy : Derivation K P P :=
    (Polynomial.derivative' (R := K[X])).restrictScalars K
  have hx : dx X = 0 := by
    change PolynomialModule.equivPolynomialSelf ((Polynomial.derivative' (R := K)).mapCoeffs X) = 0
    rw [Derivation.mapCoeffs_X, map_zero]
  have hC : dx (C f) = C f.derivative := by
    change PolynomialModule.equivPolynomialSelf
      ((Polynomial.derivative' (R := K)).mapCoeffs (C f)) =
      C (Polynomial.derivative' (R := K) f)
    rw [Derivation.mapCoeffs_C, PolynomialModule.equivPolynomialSelf_apply_eq,
      PolynomialModule.equivPolynomial_single, Polynomial.monomial_zero_left]
  have hdx : dx q = -C f.derivative := by
    change dx (X ^ 2 - C f) = -C f.derivative
    rw [map_sub, Derivation.leibniz_pow, hx, smul_zero, smul_zero, hC, zero_sub]
  have hdy : dy q = (2 : P) * X := by
    change (X ^ 2 - C f).derivative = (2 : P) * X
    simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_X_sq, map_ofNat]
  obtain ⟨a, b, hab⟩ := hf
  let a₀ : Q := red (C a)
  let b₀ : Q := red (C b)
  let half : Q := (algebraMap K Q : K →+* Q) ((2 : K)⁻¹)
  have hhalf : 2 * half = 1 := by
    change (2 : Q) * algebraMap K Q ((2 : K)⁻¹) = 1
    rw [← map_ofNat (algebraMap K Q) 2, ← map_mul, mul_inv_cancel₀ h₂, map_one]
  let δ : Derivation K P Q :=
    (half * a₀ * y) • (red.toLinearMap.compDer dy) - b₀ • (red.toLinearMap.compDer dx)
  have hδ : δ q = 1 := by
    change (half * a₀ * y) * red (dy q) - b₀ * red (dx q) = 1
    rw [hdy, hdx, map_mul, map_ofNat, map_neg]
    calc
      _ = a₀ * y ^ 2 + b₀ * red (C f.derivative) := by
        change (half * a₀ * y) * (2 * y) - b₀ * -red (C f.derivative) =
          a₀ * y ^ 2 + b₀ * red (C f.derivative)
        linear_combination (a₀ * y ^ 2) * hhalf
      _ = 1 := by
        rw [hy]
        simpa only [map_add, map_mul, map_one, a₀, b₀] using
          congrArg (fun p : K[X] => red (C p)) hab
  have hsmooth : FormallySmooth K Q := by
    have : FormallySmooth K P := FormallySmooth.comp K K[X] P
    refine Algebra.FormallySmooth.quotient_span_of_retraction (R := K) relation
      (LinearMap.pi fun _ => δ.liftKaehlerDifferential.liftBaseChange Q) ?_
    intro i
    funext j
    have hji : j = i := Subsingleton.elim j i
    subst j
    rw [LinearMap.pi_apply, Pi.single_eq_same, LinearMap.liftBaseChange_one_tmul,
      Derivation.liftKaehlerDifferential_comp_D]
    exact hδ
  refine ⟨?_, inferInstance⟩
  change FormallySmooth K (P ⧸ Ideal.span {q})
  rw [← hrange]
  exact hsmooth

end Algebra
