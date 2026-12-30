/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.RamificationInertia.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import Nyll.ValuedFieldTheory.Valuation.Subring.Ramification.RamificationAtCenter
import StacksFrontier.RingTheory.IntegralClosure.DedekindDomain

/-! # The fundamental identity for discrete valuation subrings -/

@[expose] public section

open IsDedekindDomain IsLocalRing
open ValuationSubring.DVR
  (Over isTorsionFree_integralClosure ramificationIdx_mul_inertiaDeg_eq_center
    center center_isPrime center_liesOver eq_iff_center_eq over_valuationSubringAtPrime
    primeAtCenter valuationSubringAtCenter_eq primeAtCenter_valuationSubringAtPrime
      over_iff_comap_eq)

private theorem over_iff_restricts {K F : Type*} [Field K] [Field F] [Algebra K F]
    (A : ValuationSubring K) (B : ValuationSubring F) :
    Over ↥A B ↔ ∀ x : K, algebraMap K F x ∈ B ↔ x ∈ A := by
  rw [over_iff_comap_eq]
  constructor
  · intro h x
    change x ∈ B.comap (algebraMap K F) ↔ x ∈ A
    rw [h]
  · intro h
    ext x
    exact h x

/-- The sum of ramification indices times residue degrees equals the field degree when
the integral closure is finite over the base valuation ring. -/
theorem ValuationSubring.finsum_ramificationIdx_mul_inertiaDeg_eq_finrank
    {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F]
    (A : ValuationSubring K) [IsDiscreteValuationRing A]
    [Module.Finite A (integralClosure A F)] :
    {B : ValuationSubring F | ∀ x : K, algebraMap K F x ∈ B ↔ x ∈ A}.Finite ∧
    (∀ B : ValuationSubring F, (∀ x : K, algebraMap K F x ∈ B ↔ x ∈ A) →
      IsDiscreteValuationRing B) ∧
    ∑ᶠ B : {B : ValuationSubring F // ∀ x : K, algebraMap K F x ∈ B ↔ x ∈ A},
      (letI : Algebra A B.val := (((algebraMap K F).comp A.subtype).codRestrict B.val
          fun a => (B.property a).mpr a.property).toAlgebra
       (IsLocalRing.maximalIdeal B.val).ramificationIdx A *
         (IsLocalRing.maximalIdeal B.val).inertiaDeg A) =
      Module.finrank K F := by
  let R := ↥(integralClosure A F)
  let : IsFractionRing R F := integralClosure.isFractionRing_of_finite_extension K F
  let : IsDedekindDomain R :=
    (IsIntegralClosure.isDedekindDomain_and_comap_surjective_and_quasiFinite A K F R).1
  have : Module.IsTorsionFree A R := isTorsionFree_integralClosure K
  have hp : maximalIdeal A ≠ ⊥ := IsDiscreteValuationRing.not_a_field A
  let E := {B : ValuationSubring F // ∀ x : K, algebraMap K F x ∈ B ↔ x ∈ A}
  let hOver (B : E) : Over ↥A B.val := (over_iff_restricts A B.val).2 B.property
  let centerOf (B : E) : (maximalIdeal A).primesOver R :=
    ⟨center B.val (hOver B).mem, center_isPrime B.val _, center_liesOver B.val (hOver B)⟩
  have hCenterOf : Function.Bijective centerOf := by
    constructor
    · intro B B' h
      exact Subtype.ext ((eq_iff_center_eq K B.val B'.val (hOver B) (hOver B')).mpr
        (congrArg Subtype.val h))
    · intro Q
      let v : HeightOneSpectrum R :=
        ⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver hp Q.property⟩
      let W := v.valuationSubringAtPrime F
      let hW : Over ↥A W := over_valuationSubringAtPrime v
      exact ⟨⟨W, (over_iff_restricts A W).mp hW⟩,
        Subtype.ext (congrArg HeightOneSpectrum.asIdeal
          (primeAtCenter_valuationSubringAtPrime K v))⟩
  let e := Equiv.ofBijective centerOf hCenterOf
  let : Fintype E := Fintype.ofEquiv _ e.symm
  refine ⟨Set.finite_coe_iff.mp (Finite.of_fintype E), ?_, ?_⟩
  · intro B h
    let v := primeAtCenter K B (hOver ⟨B, h⟩)
    rw [← valuationSubringAtCenter_eq K B (hOver ⟨B, h⟩)]
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot _
  · rw [finsum_eq_sum_of_fintype]
    calc
      _ = ∑ Q : (maximalIdeal A).primesOver R, Q.val.ramificationIdx A * Q.val.inertiaDeg A := by
        refine Fintype.sum_equiv e _ _ fun B ↦ ?_
        exact ramificationIdx_mul_inertiaDeg_eq_center K B.val (hOver B)
      _ = Module.finrank A R := Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal A) R
      _ = Module.finrank K F := (IsFractionRing.finrank_eq A K R F).symm
