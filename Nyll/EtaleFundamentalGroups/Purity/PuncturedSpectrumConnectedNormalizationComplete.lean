/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumConnectedNormalizationLocal
public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumConnectedLefschetzAlgebra
import StacksFrontier.RingTheory.AdicCompletion.Basic
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.HenselianFinite

/-!
# Maximal-adic completeness of connected finite normalizations

A finite local integral algebra over a complete Noetherian local ring is
complete for its own maximal ideal.  This supplies the completeness input
for the finite normalization attached to a connected punctured cover.
-/

@[expose] public section

noncomputable section

open IsLocalRing
open CategoryTheory.PreGaloisCategory
open ValuationTheory.DiscreteValuationField

namespace AlgebraicGeometry.FiniteEtale

universe u v

/-- A finite local integral algebra over a maximal-adically complete
Noetherian local ring is complete for its own maximal ideal. -/
theorem isAdicComplete_maximalIdeal_of_moduleFinite_of_integral_local
    {R : Type u} {C : Type v}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing C] [IsLocalRing C] [Algebra R C]
    [Module.Finite R C] [Algebra.IsIntegral R C] :
    IsAdicComplete (maximalIdeal C) C := by
  let I : Ideal C := (maximalIdeal R).map (algebraMap R C)
  let J : Ideal C := maximalIdeal C
  have hcompleteBase : IsAdicComplete (maximalIdeal R) C :=
    ValuationTheory.DiscreteValuationField.isAdicComplete_of_moduleFinite
      (I := maximalIdeal R) (M := C)
  have hcomplete : IsAdicComplete I C :=
    (IsAdicComplete.map_algebraMap_iff
      (I := maximalIdeal R) (M := C) (S := C)).2 hcompleteBase
  let : IsNoetherianRing C := IsNoetherianRing.of_finite R C
  have hIJ : I ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    have hmax : ((maximalIdeal C).comap
        (algebraMap R C)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R C)
        (fun x ↦ Algebra.IsIntegral.isIntegral x) (maximalIdeal C)
    rw [(IsLocalRing.maximal_ideal_unique R).unique hmax
      (maximalIdeal.isMaximal R)]
  have hJradical : J ≤ I.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P hP ↦ ?_
    rcases hP with ⟨hIP, hPprime⟩
    let : P.IsPrime := hPprime
    have hbase_le : maximalIdeal R ≤ P.comap (algebraMap R C) :=
      (Ideal.map_le_iff_le_comap).1 hIP
    have hcomap_ne_top : P.comap (algebraMap R C) ≠ ⊤ :=
      (show (P.comap (algebraMap R C)).IsPrime from inferInstance).ne_top
    have hcomap_maximal : (P.comap (algebraMap R C)).IsMaximal := by
      rw [← (maximalIdeal.isMaximal R).eq_of_le hcomap_ne_top hbase_le]
      exact maximalIdeal.isMaximal R
    have hPmaximal : P.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap
        (algebraMap R C) (fun x ↦ Algebra.IsIntegral.isIntegral x)
        P hcomap_maximal
    have hP : P = J := by
      simpa only [J] using IsLocalRing.eq_maximalIdeal hPmaximal
    rw [hP]
  obtain ⟨n, hn⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg hJradical
      J.fg_of_isNoetherianRing
  have hn' : J ^ (n + 1) ≤ I :=
    (Ideal.pow_le_pow_right (Nat.le_add_right n 1)).trans hn
  exact (completeness_preserved I J Nat.one_pos (Nat.zero_lt_succ n)
    (by simpa only [pow_one] using hIJ) hn' C).mp hcomplete

/-- The integral-closure algebra attached to a connected punctured cover of
a positive-dimensional complete normal local spectrum is complete for its
own maximal ideal. -/
theorem connectedPuncturedCover_integralClosure_isAdicComplete_maximalIdeal
    {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsIntegrallyClosed R]
    [IsAdicComplete (maximalIdeal R) R]
    (hpos : (1 : WithBot ℕ∞) ≤ ringKrullDim R)
    (W : FiniteEtale (Scheme.puncturedSpectrum R)) [IsConnected W] :
    let U := Scheme.puncturedSpectrum R
    let : Nonempty U :=
      Scheme.puncturedSpectrum_nonempty_of_one_le_ringKrullDim R hpos
    let : IsIntegral U :=
      isIntegral_of_isOpenImmersion (Scheme.puncturedSpectrumInclusion R)
    let : Algebra R U.functionField :=
      puncturedSpectrumFunctionFieldAlgebraOfPositiveDimension R hpos
    let : IsFractionRing R U.functionField :=
      puncturedSpectrumFunctionField_isFractionRing_of_positiveDimension R hpos
    let : IsIntegral W.left :=
      EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField W.left.functionField :=
      EtaleFundamentalGroups.finiteEtaleFunctionFieldAlgebra W
    let : Algebra R W.left.functionField :=
      ((algebraMap U.functionField W.left.functionField).comp
        (algebraMap R U.functionField)).toAlgebra
    let : IsScalarTower R U.functionField W.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : Module.Finite R (integralClosure R W.left.functionField) :=
      connectedPuncturedCover_integralClosure_finite_of_positiveDimension
        R hpos W
    let : IsLocalRing (integralClosure R W.left.functionField) :=
      connectedPuncturedCover_integralClosure_isLocalRing
        (R := R) hpos W
    IsAdicComplete
      (maximalIdeal (integralClosure R W.left.functionField))
      (integralClosure R W.left.functionField) := by
  intro U hU intU algRU fracRU intW algUW algRW tower
    finC localC
  exact isAdicComplete_maximalIdeal_of_moduleFinite_of_integral_local
    (R := R) (C := integralClosure R W.left.functionField)

end AlgebraicGeometry.FiniteEtale

end
