/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.StalkFunctionFieldNormalization
public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumFunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral

/-!
# Finite connected normalizations across a punctured spectrum

For a connected finite-etale cover of the puncture of a
positive-dimensional normal Noetherian local domain, the integral closure in
the cover's function field is finite over the local domain.  No finite-type
hypothesis over `ℤ`, and no dimension-two hypothesis, is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]

/-- For a connected finite-etale cover of a positive-dimensional punctured
local spectrum, the integral closure of a normal Noetherian local domain in
the cover's function field is finite. -/
theorem connectedPuncturedCover_integralClosure_finite_of_positiveDimension
    [IsNoetherianRing R] [IsIntegrallyClosed R]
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
    let : FiniteDimensional U.functionField W.left.functionField :=
      EtaleFundamentalGroups.finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable U.functionField W.left.functionField :=
      EtaleFundamentalGroups.isSeparable_functionField_of_finiteEtale_isConnected W
    Module.Finite R (integralClosure R W.left.functionField) := by
  intro U hU intU algRU fracRU intW algUW algRW tower
    finUW sepUW
  exact IsIntegralClosure.finite R U.functionField W.left.functionField
    (integralClosure R W.left.functionField)

end AlgebraicGeometry.FiniteEtale
