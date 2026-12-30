/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.AdjoinRoot
public import Nyll.SchemeTheory.RingTheory.IntegralClosure.IntegrallyClosedIntegralClosureEqAdjoinRootXPowSubC
public import StacksFrontier.RingTheory.AdjoinRoot.FractionRing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootExtraction

/-! # Integral closure in twisted Kummer root algebras -/

@[expose] public section

open Polynomial

private theorem exists_scaled_root_equiv {F : Type*} [Field F]
    (k : ℕ) (v h : F) (hh : h ≠ 0) :
    let p : F[X] := X ^ k - C v
    let q : F[X] := X ^ k - C (v * h ^ k)
    ∃ e : AdjoinRoot p ≃ₐ[F] AdjoinRoot q,
      e (AdjoinRoot.root p) = algebraMap F (AdjoinRoot q) h⁻¹ * AdjoinRoot.root q := by
  intro p q
  let : Invertible h⁻¹ := invertibleOfNonzero (inv_ne_zero hh)
  let E := algEquivCMulXAddC h⁻¹ (0 : F)
  have hX : E X = C h⁻¹ * X := by
    change algEquivCMulXAddC h⁻¹ 0 X = _
    rw [algEquivCMulXAddC_apply, aeval_X, map_zero, add_zero]
  have hC : E (C v) = C v := E.commutes v
  have hE : E p = C (h⁻¹ ^ k) * q := by
    change E (X ^ k - C v) = C (h⁻¹ ^ k) * (X ^ k - C (v * h ^ k))
    rw [map_sub, map_pow, hX, hC, mul_pow, ← map_pow, mul_sub, ← map_mul]
    rw [mul_comm v, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh, one_pow, one_mul]
  have hI : Ideal.span {q} = (Ideal.span {p}).map (E : F[X] →+* F[X]) := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {q} = Ideal.span {E p}
    rw [hE, Ideal.span_singleton_mul_left_unit]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero k (inv_ne_zero hh))).map C
  refine ⟨Ideal.quotientEquivAlg (Ideal.span {p}) (Ideal.span {q}) E hI, ?_⟩
  change (Ideal.quotientEquivAlg (Ideal.span {p}) (Ideal.span {q}) E hI)
    (Ideal.Quotient.mk (Ideal.span {p}) X) = _
  rw [Ideal.quotientEquivAlg_mk, hX, map_mul]
  rfl

/-- Over a normal domain the root chart itself is the integral closure.
The generator is sent to the root divided by the twisting factor. -/
theorem IsIntegrallyClosed.exists_kummer_chart_equiv
    {B F : Type*} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Field F] [Algebra B F] [IsFractionRing B F]
    (k : ℕ) (hk : IsUnit (k : B)) (v : B) (hv : IsUnit v) (h : F) (hh : h ≠ 0) (g : F)
    (hg : g = algebraMap B F v * h ^ k) :
    ∃ e : AdjoinRoot (X ^ k - C v) ≃ₐ[B] integralClosure B (AdjoinRoot (X ^ k - C g)),
      (e (AdjoinRoot.root (X ^ k - C v))).val =
        algebraMap F (AdjoinRoot (X ^ k - C g)) h⁻¹ * AdjoinRoot.root (X ^ k - C g) ∧
      integralClosure B (AdjoinRoot (X ^ k - C g)) =
        Algebra.adjoin B {(algebraMap F (AdjoinRoot (X ^ k - C g)) h⁻¹ *
          AdjoinRoot.root (X ^ k - C g))} := by
  subst g
  let p : B[X] := X ^ k - C v
  let q : F[X] := X ^ k - C (algebraMap B F v)
  let r : F[X] := X ^ k - C (algebraMap B F v * h ^ k)
  let scaledRoot : AdjoinRoot r := algebraMap F (AdjoinRoot r) h⁻¹ * AdjoinRoot.root r
  have hq : q = p.map (algebraMap B F) := by
    simp only [p, q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hk0 : k ≠ 0 := fun hz => hk.ne_zero (by rw [hz, Nat.cast_zero])
  obtain ⟨τ, hτ⟩ := exists_scaled_root_equiv k (algebraMap B F v) h hh
  let E : AdjoinRoot q ≃ₐ[B] AdjoinRoot r := τ.restrictScalars B
  have hroot : E (AdjoinRoot.root q) = scaledRoot := hτ
  have hClosure : integralClosure B (AdjoinRoot r) = Algebra.adjoin B {scaledRoot} := by
    rw [← integralClosure_map_algEquiv E,
      IsIntegrallyClosed.integralClosure_eq_adjoin_root_X_pow_sub_C_of_isUnit k v hk hv,
      AlgHom.map_adjoin_singleton]
    exact congrArg (fun x : AdjoinRoot r => Algebra.adjoin B {x}) hroot
  let ι : AdjoinRoot p →ₐ[B] AdjoinRoot q :=
    { toRingHom := Stacks.AdjoinRootFraction.toMapAdjoinRoot F hq
      commutes' := fun b => by
        change Stacks.AdjoinRootFraction.toMapAdjoinRoot F hq (algebraMap B (AdjoinRoot p) b) =
          algebraMap B (AdjoinRoot q) b
        rw [AdjoinRoot.algebraMap_eq, Stacks.AdjoinRootFraction.toMapAdjoinRoot_of,
          ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply B F (AdjoinRoot q)] }
  let ψ := E.toAlgHom.comp ι
  have hψ : ψ (AdjoinRoot.root p) = scaledRoot := by
    change E (Stacks.AdjoinRootFraction.toMapAdjoinRoot F hq (AdjoinRoot.root p)) = scaledRoot
    rw [Stacks.AdjoinRootFraction.toMapAdjoinRoot_root, hroot]
  have hRange : ψ.range = integralClosure B (AdjoinRoot r) := by
    rw [← Algebra.map_top, ← AdjoinRoot.adjoinRoot_eq_top, AlgHom.map_adjoin_singleton,
      hψ, hClosure]
  have hInjective : Function.Injective ψ := E.injective.comp
    (Stacks.AdjoinRootFraction.toMapAdjoinRoot_injective F hq (monic_X_pow_sub_C v hk0))
  exact ⟨(AlgEquiv.ofInjective ψ hInjective).trans (Subalgebra.equivOfEq _ _ hRange),
    hψ, hClosure⟩

/-- Twisting the coefficient by a power transports the integral Kummer root and its finite étale
algebra structure. -/
theorem IsIntegrallyClosed.integralClosure_eq_adjoin_and_etale_and_finite_of_eq_mul_pow
    {B F : Type*} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Field F] [Algebra B F] [IsFractionRing B F]
    (k : ℕ) (hk : IsUnit (k : B)) (v : B) (hv : IsUnit v) (h : F) (hh : h ≠ 0) (g : F)
    (hg : g = algebraMap B F v * h ^ k) :
    integralClosure B (AdjoinRoot (X ^ k - C g : F[X])) =
        Algebra.adjoin B {(algebraMap F (AdjoinRoot (X ^ k - C g : F[X])) h⁻¹ * AdjoinRoot.root (X ^
          k - C g))} ∧
      Algebra.Etale B (integralClosure B (AdjoinRoot (X ^ k - C g : F[X]))) ∧
      Module.Finite B (integralClosure B (AdjoinRoot (X ^ k - C g : F[X]))) := by
  let p : B[X] := X ^ k - C v
  have hk0 : k ≠ 0 := fun hz => hk.ne_zero (by rw [hz, Nat.cast_zero])
  obtain ⟨chart, _, hClosure⟩ :=
    IsIntegrallyClosed.exists_kummer_chart_equiv k hk v hv h hh g hg
  have hp : (X ^ k - C (hv.unit : B) : B[X]) = p := congrArg (fun x => X ^ k - C x) hv.unit_spec
  let e := (AdjoinRoot.algEquivOfEq B _ _ hp).trans
    chart
  have : Algebra.Etale B (AdjoinRoot (X ^ k - C (hv.unit : B) : B[X])) :=
    Stacks.Kummer.etale_adjoinRoot_unit hk hk0 hv.unit
  have : Module.Finite B (AdjoinRoot (X ^ k - C (hv.unit : B) : B[X])) :=
    Stacks.Kummer.finite_adjoinRoot_unit hk0 hv.unit
  exact ⟨hClosure, Algebra.Etale.of_equiv e, Module.Finite.equiv e.toLinearEquiv⟩
