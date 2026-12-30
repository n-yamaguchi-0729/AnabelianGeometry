/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Comparing fiber dimensions on two reciprocal affine charts

Both fibers at one survive restriction to the overlap. The reciprocal equation makes
their defining ideals equal there, and freeness gives the same rank at every value.
-/

public section

open Polynomial

universe u

private theorem quotientTower (K A B : Type u) [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] (I : Ideal A) :
    IsScalarTower K (A ⧸ I) (B ⧸ I.map (algebraMap A B)) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change Ideal.Quotient.mk _ (algebraMap K B x) =
    algebraMap (A ⧸ I) _ (Ideal.Quotient.mk I (algebraMap K A x))
  rw [Ideal.Quotient.algebraMap_quotient_map_quotient, IsScalarTower.algebraMap_apply K A B]

private theorem fiberRank {K D : Type u} [Field K] [CommRing D] [IsDomain D] [Algebra K D]
    (a : D) (hfin : (aeval a : K[X] →ₐ[K] D).toRingHom.Finite)
    (hinj : Function.Injective (aeval a : K[X] →ₐ[K] D)) (x y : K) :
    Module.finrank K (D ⧸ Ideal.span {a - algebraMap K D x}) =
      Module.finrank K (D ⧸ Ideal.span {a - algebraMap K D y}) := by
  let : Algebra K[X] D := (aeval a : K[X] →ₐ[K] D).toRingHom.toAlgebra
  let : IsScalarTower K K[X] D := IsScalarTower.of_algebraMap_eq fun c =>
    ((aeval a : K[X] →ₐ[K] D).commutes c).symm
  let : Module.Finite K[X] D := hfin
  let : Module.IsTorsionFree K[X] D := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have specialize (c : K) : Module.finrank K (D ⧸ Ideal.span {a - algebraMap K D c}) =
      Module.finrank K[X] D := by
    let I : Ideal K[X] := Ideal.span {X - C c}
    have mapped : I.map (algebraMap K[X] D) = Ideal.span {a - algebraMap K D c} := by
      change (Ideal.span {X - C c}).map (algebraMap K[X] D) = _
      rw [Ideal.map_span, Set.image_singleton, map_sub]
      change Ideal.span {(aeval a : K[X] →ₐ[K] D) X - (aeval a : K[X] →ₐ[K] D) (C c)} = _
      rw [aeval_X, aeval_C]
    let e : (K[X] ⧸ I) ≃ₐ[K] K := Polynomial.quotientSpanXSubCAlgEquiv c
    let : IsDomain (K[X] ⧸ I) := e.toMulEquiv.isDomain_iff.mpr inferInstance
    let : Module.Free K (K[X] ⧸ I) := Module.Free.of_equiv e.toLinearEquiv.symm
    let Q : Type u := D ⧸ I.map (algebraMap K[X] D)
    let : IsScalarTower K (K[X] ⧸ I) Q := quotientTower K K[X] D I
    let base : Q ≃ₗ[K[X] ⧸ I] TensorProduct K[X] (K[X] ⧸ I) D :=
      AlgEquiv.toLinearEquiv (R := K[X] ⧸ I) (A₁ := Q) (A₂ := TensorProduct K[X] (K[X] ⧸ I) D)
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor D I)
    let : Module.Free (K[X] ⧸ I) Q := Module.Free.of_equiv base.symm
    rw [← mapped, ← Module.finrank_mul_finrank K (K[X] ⧸ I) Q,
      e.toLinearEquiv.finrank_eq, Module.finrank_self, one_mul, base.finrank_eq]
    exact Module.finrank_baseChange
  exact (specialize x).trans (specialize y).symm

private theorem atOne {K D O : Type u} [Field K] [CommRing D] [CommRing O]
    [Algebra K D] [Algebra K O] (φ : D →ₐ[K] O) (a : D)
    (h : let : Algebra D O := φ.toRingHom.toAlgebra; IsLocalization.Away a O) :
    Module.finrank K (D ⧸ Ideal.span {a - 1}) =
      Module.finrank K (O ⧸ Ideal.span {φ a - 1}) := by
  let : Algebra D O := φ.toRingHom.toAlgebra
  let : IsScalarTower K D O := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  let : IsLocalization.Away a O := h
  let I : Ideal D := Ideal.span {a - 1}
  let Q : Type u := O ⧸ I.map (algebraMap D O)
  let : IsScalarTower K (D ⧸ I) Q := quotientTower K D O I
  have value : algebraMap D (D ⧸ I) a = 1 := by
    rw [← sub_eq_zero, ← map_one (algebraMap D (D ⧸ I)), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have units : Algebra.algebraMapSubmonoid (D ⧸ I) (Submonoid.powers a) ≤
      IsUnit.submonoid (D ⧸ I) := by
    rw [Algebra.algebraMapSubmonoid_powers, value]
    exact Submonoid.powers_le.mpr (show IsUnit (1 : D ⧸ I) from isUnit_one)
  have mapped : I.map (algebraMap D O) = Ideal.span {φ a - 1} := by
    change (Ideal.span {a - 1}).map (algebraMap D O) = _
    rw [Ideal.map_span, Set.image_singleton, map_sub, map_one]
    rfl
  rw [← mapped]
  exact ((IsLocalization.atUnits (D ⧸ I) _
    (S := Q) units).restrictScalars K).toLinearEquiv.finrank_eq

private theorem reciprocalSpan {O : Type u} [CommRing O] {a b : O} (h : a * b = 1) :
    Ideal.span {a - 1} ≤ Ideal.span {b - 1} := by
  refine (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨-a, ?_⟩)
  rw [mul_neg, mul_comm (b - 1), mul_sub, h, mul_one, neg_sub]

/-- The degree of the fiber on one chart agrees with the degree over infinity. -/
theorem Algebra.finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one
    {K : Type u} [Field K] {D E O : Type u} [CommRing D] [CommRing E] [CommRing O]
    [IsDomain D] [IsDomain E] [Algebra K D] [Algebra K E] [Algebra K O]
    (φ : D →ₐ[K] O) (ψ : E →ₐ[K] O) (a : D) (b : E)
    (hφ : let : Algebra D O := φ.toRingHom.toAlgebra; IsLocalization.Away a O)
    (hψ : let : Algebra E O := ψ.toRingHom.toAlgebra; IsLocalization.Away b O)
    (hab : φ a * ψ b = 1)
    (hfinD : (Polynomial.aeval a : K[X] →ₐ[K] D).toRingHom.Finite)
    (hfinE : (Polynomial.aeval b : K[X] →ₐ[K] E).toRingHom.Finite)
    (hinj : Function.Injective (Polynomial.aeval a : K[X] →ₐ[K] D))
    (x : K) :
    Module.finrank K (D ⧸ Ideal.span {a - algebraMap K D x}) =
      Module.finrank K (E ⧸ Ideal.span {b}) := by
  have ha : Transcendental K a := transcendental_iff_injective.mpr hinj
  have hφinj : Function.Injective φ := by
    let : Algebra D O := φ.toRingHom.toAlgebra
    let : IsLocalization.Away a O := hφ
    exact IsLocalization.injective (M := Submonoid.powers a) O
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha.ne_zero)
  have hb : Transcendental K b := by
    let : Invertible (φ a) := ⟨ψ b, (mul_comm _ _).trans hab, hab⟩
    intro alg
    have inv : ⅟ (φ a) = ψ b := invOf_eq_right_inv hab
    apply ha
    apply (isAlgebraic_algHom_iff φ hφinj).mp
    apply IsAlgebraic.invOf_iff.mp
    rw [inv]
    exact alg.algHom ψ
  have left := fiberRank a hfinD hinj x 1
  have right := fiberRank b hfinE (transcendental_iff_injective.mp hb) 1 0
  rw [map_one] at left
  rw [map_one, map_zero, sub_zero] at right
  have same := le_antisymm (reciprocalSpan hab) (reciprocalSpan ((mul_comm _ _).trans hab))
  rw [left, ← right, atOne φ a hφ, atOne ψ b hψ, same]
