/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.UnitAbsorption.Compositum
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Residue
public import Nyll.EtaleFundamentalGroups.Purity.Local.DimensionOne
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Smooth.Flat
public import Nyll.EtaleFundamentalGroups.Kummer.UnitAbsorption.PureRadicalTame

/-!
# Finite-etale unit absorption over the pure uniformizer radical

This file is intentionally developed after the actual-compositum witness.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v w x

/--
The chosen finite-etale unit-root factor is finite etale over the pure
uniformizer radical as well.

The algebra map from the pure radical is the concrete map produced by
`exists_finiteEtale_unitFactor_for_prescribed_uniformizerRoot`.  Its value on
the radical root is part of that construction, not an unramifiedness
hypothesis.
-/
theorem unitFactor_etale_over_uniformizerRadical
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, w} K) (target : DVF.{v, x} L)
    [base.valuation.HasExtension target.valuation]
    [CharZero base.residueField]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (hvarpi : base.valuation.IsUniformizer (varpi : K))
    (delta : AlgebraicClosure L)
    (q : target.valuationSubring[X])
    (hqMonic : q.Monic)
    (hqMap : q.map (algebraMap target.valuationSubring L) = minpoly L delta)
    (hqEtale : Algebra.Etale target.valuationSubring (AdjoinRoot q))
    (radicalToUnitFactor :
      AdjoinRoot
          (X ^ ramificationIndex base target - C varpi) →ₐ[base.valuationSubring]
        AdjoinRoot q) :
    letI : Algebra
        (AdjoinRoot (X ^ ramificationIndex base target - C varpi))
        (AdjoinRoot q) := radicalToUnitFactor.toRingHom.toAlgebra
    Algebra.Etale
      (AdjoinRoot (X ^ ramificationIndex base target - C varpi))
      (AdjoinRoot q) := by
  exact unitFactor_etale_over_uniformizerRadical_of_residue_isSeparable
    base target varpi hvarpi delta q hqMonic hqMap hqEtale radicalToUnitFactor

/--
The prescribed-root unit-absorption construction, with its actual-compositum
data, is finite etale over the pure uniformizer radical.

The final etaleness assertion is a conclusion of the ramification-tower
argument above.  It is not among the hypotheses of the unit-factor
construction.
-/
theorem exists_finiteEtale_unitFactor_etale_over_prescribed_uniformizerRoot
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, w} K) (target : DVF.{v, x} L)
    [base.valuation.HasExtension target.valuation]
    [CharZero base.residueField]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (hvarpi : base.valuation.IsUniformizer (varpi : K))
    (pi : target.valuationSubring)
    (unit : target.valuationSubringˣ)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hdecomp :
      integerMap base target varpi =
        (unit : target.valuationSubring) *
          pi ^ ramificationIndex base target)
    (alpha : AlgebraicClosure L)
    (halphaPow :
      alpha ^ ramificationIndex base target =
        algebraMap K (AlgebraicClosure L) (varpi : K)) :
    ∃ (delta : AlgebraicClosure L) (q : target.valuationSubring[X])
      (unitFactorEquiv :
        AdjoinRoot (q.map (algebraMap target.valuationSubring L)) ≃ₐ[L]
          IntermediateField.adjoin L ({delta} : Set (AlgebraicClosure L)))
      (radicalToUnitFactor :
        AdjoinRoot
            (X ^ ramificationIndex base target - C varpi) →ₐ[base.valuationSubring]
          AdjoinRoot q),
      delta ^ ramificationIndex base target =
          algebraMap L (AlgebraicClosure L) (unit : L) ∧
        alpha = delta * algebraMap L (AlgebraicClosure L) (pi : L) ∧
          q.Monic ∧
            q.map (algebraMap target.valuationSubring L) = minpoly L delta ∧
              q ∣ X ^ ramificationIndex base target -
                C (unit : target.valuationSubring) ∧
                Algebra.Etale target.valuationSubring (AdjoinRoot q) ∧
                  Module.Finite target.valuationSubring (AdjoinRoot q) ∧
                    (IntermediateField.adjoin L
                        ({delta} : Set (AlgebraicClosure L))).restrictScalars K =
                      (IsScalarTower.toAlgHom K L
                          (AlgebraicClosure L)).fieldRange ⊔
                        IntermediateField.adjoin K
                          ({alpha} : Set (AlgebraicClosure L)) ∧
                      unitFactorEquiv
                          (AdjoinRoot.root
                            (q.map (algebraMap target.valuationSubring L))) =
                        IntermediateField.AdjoinSimple.gen L delta ∧
                        radicalToUnitFactor
                            (AdjoinRoot.root
                              (X ^ ramificationIndex base target - C varpi)) =
                          AdjoinRoot.root q *
                            algebraMap target.valuationSubring
                              (AdjoinRoot q) pi ∧
                          (letI : Algebra
                              (AdjoinRoot
                                (X ^ ramificationIndex base target - C varpi))
                              (AdjoinRoot q) :=
                            radicalToUnitFactor.toRingHom.toAlgebra
                           Algebra.Etale
                              (AdjoinRoot
                                (X ^ ramificationIndex base target - C varpi))
                              (AdjoinRoot q)) := by
  obtain ⟨delta, q, unitFactorEquiv, radicalToUnitFactor,
      hdeltaPow, halpha, hqMonic, hqMap, hqDvd, hqEtale, hqFinite,
      hCompositum, hUnitFactorRoot, hRadicalToUnitFactorRoot⟩ :=
    exists_finiteEtale_unitFactor_for_prescribed_uniformizerRoot
      base target varpi pi unit hpi hdecomp alpha halphaPow
  have hPureEtale :=
    unitFactor_etale_over_uniformizerRadical
      base target varpi hvarpi delta q hqMonic hqMap hqEtale
        radicalToUnitFactor
  exact ⟨delta, q, unitFactorEquiv, radicalToUnitFactor,
    hdeltaPow, halpha, hqMonic, hqMap, hqDvd, hqEtale, hqFinite,
    hCompositum, hUnitFactorRoot, hRadicalToUnitFactorRoot, hPureEtale⟩

end EtaleFundamentalGroups.Kummer

end
