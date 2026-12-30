/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.MumfordTruncation
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordBijectiveKerMapBaseChange
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordBijectiveCokerMapBaseChange
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Local constancy of the fibre Euler characteristic -/

public section

universe u

open scoped TensorProduct

namespace TwoChartCech

open Mumford

theorem isLocallyConstant_fibreEulerChar
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)] :
    IsLocallyConstant fun 𝔭 : PrimeSpectrum R =>
      (Module.finrank 𝔭.asIdeal.ResidueField
          (LinearMap.ker (d.baseChange 𝔭.asIdeal.ResidueField)) : ℤ)
        - Module.finrank 𝔭.asIdeal.ResidueField
            ((𝔭.asIdeal.ResidueField ⊗[R] C1) ⧸ LinearMap.range (d.baseChange
              𝔭.asIdeal.ResidueField)) := by
  have := finite_K0 d
  have := flat_K0 d
  have : Module.FinitePresentation R (K0 d) := Module.finitePresentation_of_finite R _
  have varying : IsLocallyConstant (Module.rankAtStalk (R := R) (K0 d)) :=
    Module.isLocallyConstant_rankAtStalk
  let offset := Module.finrank R (Fin (Mumford.rank d) → R)
  convert varying.comp (fun m => (m : ℤ) - offset) using 1
  funext p
  let k := p.asIdeal.ResidueField
  have : Nontrivial R := (algebraMap R k).domain_nontrivial
  let δ := (dK d).baseChange k
  have source := δ.finrank_range_add_finrank_ker
  have target := δ.range.finrank_quotient_add_finrank
  rw [Module.finrank_baseChange] at target
  have cycles := LinearEquiv.ofBijective _ (bijective_kerMapBaseChange d k)
  have classes := LinearEquiv.ofBijective _ (bijective_cokerMapBaseChange d k)
  rw [← cycles.finrank_eq, ← classes.finrank_eq]
  change (Module.finrank k δ.ker : ℤ) - Module.finrank k (_ ⧸ δ.range) =
    (Module.rankAtStalk (R := R) (K0 d) p : ℤ) - Module.finrank R (Fin (Mumford.rank d) → R)
  rw [Module.rankAtStalk_eq]
  change _ = (Module.finrank k (k ⊗[R] ↥(K0 d)) : ℤ) - _
  omega

end TwoChartCech
