/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.UnitAbsorption.HigherRadicalActualFactor
public import Nyll.EtaleFundamentalGroups.Kummer.Henselian.UniformizerDecomposition
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteIntegralClosure

/-!
# Actual higher-radical factors over a complete discrete valuation field

For a finite separable extension of a complete discrete valuation field, the
actual integral closure supplies the target complete valuation and the finite
extension of valuation rings.  Consequently the higher-radical actual-factor
construction can be applied at the intrinsic ramification index without
assuming a target valuation ring, its finiteness, a target uniformizer, or a
root in an algebraic closure.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe uK uKv uL uLv

/-- A prescribed root whose exponent is divisible by the intrinsic
ramification index produces the actual finite-etale higher-radical factor.

Unlike the degree-factorial wrapper, the target complete valuation is part
of the input.  This is the form consumed by the product of the *actual*
ramification indices over a boundary divisor. -/
theorem exists_higherRadicalActualFactorData_of_completeTarget_of_root
    {K : Type uK} {L : Type uL} [Field K] [Field L] [Algebra K L]
    (base : CompleteDVF.{uK, uKv} K)
    (target : CompleteDVF.{uL, uLv} L)
    [base.valuation.HasExtension target.valuation]
    [CharZero base.residueField]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (hvarpi : base.valuation.IsUniformizer (varpi : K))
    (N : ℕ)
    (hdiv : ramificationIndex base.toDVF target.toDVF ∣ N)
    (beta : AlgebraicClosure L)
    (hbeta :
      beta ^ N =
        algebraMap K (AlgebraicClosure L) (varpi : K)) :
    ∃ (pi : target.valuationSubring)
        (unit : target.valuationSubringˣ),
      target.valuation.IsUniformizer (pi : L) ∧
        integerMap base.toDVF target.toDVF varpi =
          (unit : target.valuationSubring) *
            pi ^ ramificationIndex base.toDVF target.toDVF ∧
        Nonempty
          (HigherRadicalActualFactorData
            base.toDVF target.toDVF varpi N beta) := by
  obtain ⟨pi, hpi⟩ := target.exists_uniformizer
  obtain ⟨unit, hdecomp⟩ :=
    exists_unit_mul_target_uniformizer_pow_eq_base_uniformizer_image_of_dvf
      base.toDVF target.toDVF hvarpi hpi
  refine ⟨pi, unit, hpi, hdecomp, ?_⟩
  exact higherRadicalActualFactorData
    base.toDVF target.toDVF varpi hvarpi pi unit hpi hdecomp
    N hdiv beta hbeta

/-- Non-coordinate form of
`exists_higherRadicalActualFactorData_of_completeTarget_of_root`: a positive
prescribed common exponent also supplies its root in the algebraic closure.
-/
theorem exists_higherRadicalActualFactorData_of_completeTarget
    {K : Type uK} {L : Type uL} [Field K] [Field L] [Algebra K L]
    (base : CompleteDVF.{uK, uKv} K)
    (target : CompleteDVF.{uL, uLv} L)
    [base.valuation.HasExtension target.valuation]
    [CharZero base.residueField]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (hvarpi : base.valuation.IsUniformizer (varpi : K))
    (N : ℕ) (hN : 0 < N)
    (hdiv : ramificationIndex base.toDVF target.toDVF ∣ N) :
    ∃ (pi : target.valuationSubring)
        (unit : target.valuationSubringˣ)
        (beta : AlgebraicClosure L),
      target.valuation.IsUniformizer (pi : L) ∧
        integerMap base.toDVF target.toDVF varpi =
          (unit : target.valuationSubring) *
            pi ^ ramificationIndex base.toDVF target.toDVF ∧
        beta ^ N =
          algebraMap K (AlgebraicClosure L) (varpi : K) ∧
        Nonempty
          (HigherRadicalActualFactorData
            base.toDVF target.toDVF varpi N beta) := by
  obtain ⟨beta, hbeta⟩ :=
    IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure L) (varpi : K)) hN
  obtain ⟨pi, unit, hpi, hdecomp, hfactor⟩ :=
    exists_higherRadicalActualFactorData_of_completeTarget_of_root
      base target varpi hvarpi N hdiv beta hbeta
  exact ⟨pi, unit, beta, hpi, hdecomp, hbeta, hfactor⟩

universe u v w

/-- Choose a complete extension with finite valuation ring and bound the
ramification index using the fundamental identity. -/
theorem exists_completeTarget_finite_ramificationIndex_le_finrank
    {K : Type u} {L : Type w} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (base : CompleteDVF.{u, v} K) :
    ∃ target : CompleteDVF.{w, 0} L,
      ∃ hExt : base.valuation.HasExtension target.valuation,
        let : base.valuation.HasExtension target.valuation := hExt
        let e := ramificationIndex base.toDVF target.toDVF
        Module.Finite base.valuationSubring target.valuationSubring ∧
          0 < e ∧ e ≤ Module.finrank K L := by
  obtain ⟨target, hExt, hIntegralClosure, hFundamental⟩ :=
    exists_integralClosure_standard_fundamental_identity
      (K := K) (L := L) base
  refine ⟨target, hExt, ?_⟩
  let : base.valuation.HasExtension target.valuation := hExt
  let : IsScalarTower base.valuationSubring target.valuationSubring L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsIntegralClosure target.valuationSubring
      base.valuationSubring L := hIntegralClosure
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_isIntegralClosure
      (K := K) (L := L) base target
  let e := ramificationIndex base.toDVF target.toDVF
  have he : 0 < e := dvfRamificationIndex_pos base.toDVF target.toDVF
  have heDegree : e ≤ Module.finrank K L := by
    calc
      e ≤ e * residueDegree base.toDVF target.toDVF :=
        Nat.le_mul_of_pos_right e (residueDegree_pos base target)
      _ = degree base.toDVF target.toDVF := hFundamental.symm
      _ = Module.finrank K L := degree_eq_finrank base.toDVF target.toDVF
  exact ⟨inferInstance, he, heDegree⟩

/-- A specified uniformizer of a complete DVF has an actual finite-etale
higher-radical factor in every finite separable field extension, at the
intrinsic ramification exponent of the canonical target valuation.

The target complete valuation, finite extension of valuation rings, target
uniformizer and unit decomposition, and the required root in the algebraic
closure are all constructed in the proof. -/
theorem exists_higherRadicalActualFactorData_of_completeBase
    {K : Type u} {L : Type w} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (base : CompleteDVF.{u, v} K)
    [CharZero base.residueField]
    (varpi : base.valuationSubring)
    (hvarpi : base.valuation.IsUniformizer (varpi : K)) :
    ∃ target : CompleteDVF.{w, 0} L,
      ∃ hExt : base.valuation.HasExtension target.valuation,
        let : base.valuation.HasExtension target.valuation := hExt
        let e := ramificationIndex base.toDVF target.toDVF
        ∃ (pi : target.valuationSubring)
            (unit : target.valuationSubringˣ)
            (beta : AlgebraicClosure L),
          target.valuation.IsUniformizer (pi : L) ∧
            integerMap base.toDVF target.toDVF varpi =
              (unit : target.valuationSubring) * pi ^ e ∧
            beta ^ e =
              algebraMap K (AlgebraicClosure L) (varpi : K) ∧
            Nonempty
              (HigherRadicalActualFactorData
                base.toDVF target.toDVF varpi e beta) := by
  obtain ⟨target, hExt, hFinite, he, _⟩ :=
    exists_completeTarget_finite_ramificationIndex_le_finrank (L := L) base
  refine ⟨target, hExt, ?_⟩
  let : base.valuation.HasExtension target.valuation := hExt
  let : Module.Finite base.valuationSubring target.valuationSubring := hFinite
  exact exists_higherRadicalActualFactorData_of_completeTarget
    base target varpi hvarpi _ he (dvd_refl _)

/-- Construct a factor for a prescribed factorial root. Every local
ramification index bounded by the degree divides the factorial. -/
theorem exists_higherRadicalActualFactorData_factorial_of_completeBase_of_root
    {K : Type u} {L : Type w} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (base : CompleteDVF.{u, v} K)
    [CharZero base.residueField]
    (varpi : base.valuationSubring)
    (hvarpi : base.valuation.IsUniformizer (varpi : K))
    (D : ℕ) (hdegree : Module.finrank K L ≤ D)
    (beta : AlgebraicClosure L)
    (hbeta :
      beta ^ D.factorial =
        algebraMap K (AlgebraicClosure L) (varpi : K)) :
    ∃ target : CompleteDVF.{w, 0} L,
      ∃ hExt : base.valuation.HasExtension target.valuation,
        let : base.valuation.HasExtension target.valuation := hExt
        let e := ramificationIndex base.toDVF target.toDVF
        ∃ (pi : target.valuationSubring)
            (unit : target.valuationSubringˣ),
          target.valuation.IsUniformizer (pi : L) ∧
            integerMap base.toDVF target.toDVF varpi =
              (unit : target.valuationSubring) * pi ^ e ∧
            Nonempty
              (HigherRadicalActualFactorData
                base.toDVF target.toDVF varpi D.factorial beta) := by
  obtain ⟨target, hExt, hFinite, he, heDegree⟩ :=
    exists_completeTarget_finite_ramificationIndex_le_finrank (L := L) base
  refine ⟨target, hExt, ?_⟩
  let : base.valuation.HasExtension target.valuation := hExt
  let : Module.Finite base.valuationSubring target.valuationSubring := hFinite
  exact exists_higherRadicalActualFactorData_of_completeTarget_of_root
    base target varpi hvarpi D.factorial (Nat.dvd_factorial he (heDegree.trans hdegree))
    beta hbeta

/-- A degree bound produces an actual finite-étale higher-radical factor at
the common exponent `D.factorial`.

The target valuation, its finite valuation ring, the local ramification
index divisibility, the target uniformizer decomposition, and the prescribed
factorial root are all constructed in the proof. -/
theorem exists_higherRadicalActualFactorData_factorial_of_completeBase
    {K : Type u} {L : Type w} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (base : CompleteDVF.{u, v} K)
    [CharZero base.residueField]
    (varpi : base.valuationSubring)
    (hvarpi : base.valuation.IsUniformizer (varpi : K))
    (D : ℕ) (hdegree : Module.finrank K L ≤ D) :
    ∃ target : CompleteDVF.{w, 0} L,
      ∃ hExt : base.valuation.HasExtension target.valuation,
        let : base.valuation.HasExtension target.valuation := hExt
        let e := ramificationIndex base.toDVF target.toDVF
        ∃ (pi : target.valuationSubring)
            (unit : target.valuationSubringˣ)
            (beta : AlgebraicClosure L),
          target.valuation.IsUniformizer (pi : L) ∧
            integerMap base.toDVF target.toDVF varpi =
              (unit : target.valuationSubring) * pi ^ e ∧
            beta ^ D.factorial =
              algebraMap K (AlgebraicClosure L) (varpi : K) ∧
            Nonempty
              (HigherRadicalActualFactorData
                base.toDVF target.toDVF varpi D.factorial beta) := by
  obtain ⟨beta, hbeta⟩ :=
    IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure L) (varpi : K))
      (Nat.factorial_pos D)
  obtain ⟨target, hExt, pi, unit, hpi, hdecomp, hfactor⟩ :=
    exists_higherRadicalActualFactorData_factorial_of_completeBase_of_root
      base varpi hvarpi D hdegree beta hbeta
  exact ⟨target, hExt, pi, unit, beta, hpi, hdecomp, hbeta, hfactor⟩

end EtaleFundamentalGroups.Kummer

end
