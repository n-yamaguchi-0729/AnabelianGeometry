/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Unramified.LocalRing
import StacksFrontier.RingTheory.DiscreteValuationRing.Unramified

/-! # Discrete valuation rings at closed points of a standard smooth curve -/

@[expose] public section

open IsLocalRing

universe u v

theorem Algebra.IsStandardSmoothOfRelativeDimension.isDiscreteValuationRing_localization_atPrime
    {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k A] (p : Ideal A) [p.IsMaximal] :
    ∃ _ : IsDomain (Localization.AtPrime p), IsDiscreteValuationRing (Localization.AtPrime p) := by
  obtain ⟨chart, hchart⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 k A
  let P := MvPolynomial (Fin 1) k
  let : Algebra P A := chart.toRingHom.toAlgebra
  have : Algebra.Etale P A := hchart
  let q : Ideal P := p.under P
  have hq : q.IsMaximal := by
    let : Field (A ⧸ p) := Ideal.Quotient.field p
    have : IsJacobsonRing P := isJacobsonRing_of_finiteType (A := k) (B := P)
    have : Module.Finite P (A ⧸ p) := finite_of_finite_type_of_isJacobsonRing P _
    have : Algebra.IsIntegral P (A ⧸ p) := Algebra.IsIntegral.of_finite P _
    have hker : RingHom.ker (algebraMap P (A ⧸ p)) = q := by
      rw [RingHom.ker_eq_comap_bot, IsScalarTower.algebraMap_eq P A (A ⧸ p),
        ← Ideal.comap_comap, Ideal.Quotient.algebraMap_eq, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    rw [← hker, RingHom.ker_eq_comap_bot]
    exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal _
  let e : P ≃ₐ[k] Polynomial k := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  have : IsPrincipalIdealRing P := IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  have hq0 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hq
    (fun h ↦ Polynomial.not_isField (R := k) (e.symm.toMulEquiv.isField h))
  let B := Localization.AtPrime q
  let L := Localization.AtPrime p
  have : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain P hq0 B
  let : Algebra B L := Localization.AtPrime.algebraOfLiesOver q p
  have : Algebra.EssFiniteType B L := Algebra.EssFiniteType.of_comp P B L
  have : Algebra.FormallyUnramified B L := Algebra.FormallyUnramified.of_restrictScalars P B L
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨hL, hDVR, -, -⟩ := IsDiscreteValuationRing.of_formallyUnramified (S := L) hϖ
  exact ⟨hL, hDVR⟩
