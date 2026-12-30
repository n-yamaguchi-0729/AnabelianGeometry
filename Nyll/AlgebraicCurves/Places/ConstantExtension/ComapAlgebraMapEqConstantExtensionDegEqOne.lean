/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ConstantFieldExtension
public import Mathlib.Data.Finset.Option
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentAlgebraMap
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.FunctionFields.Constants.FiniteDimensionalSeparableAdjoinConstantExtensionPerfectField
public import Nyll.AlgebraicCurves.Places.ConstantExtension.RationalPlaceLift

/-! # Lifting rational places under algebraic extensions of constants -/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_exists_comap_algebraMap_eq_of_constantFieldExtension_of_deg_eq_one_of_isAlgebraic

open AlgebraicCurve
open AlgebraicCurve.Place.ConstantFieldExtension
namespace RatPlaceExt

section Decomp

variable {K F K' : Type*} (F' : Type*) [Field K] [Field F] [Field K'] [Field F']
  [Algebra K F] [Algebra K' F'] [Algebra K K'] [Algebra F F'] [Algebra K F']
  [IsScalarTower K K' F'] [IsScalarTower K F F']
  {ι : Type*} (B : Module.Basis ι K K') (P : Place K F)

theorem exists_digit (hP : P.deg = 1) {π : P.toValuationSubring}
    (hπ : Irreducible π) (o : P.toValuationSubring) :
    ∃ a : K, ∃ o' : P.toValuationSubring,
      o = algebraMap K P.toValuationSubring a + π * o' ∧ (o = 0 → o' = 0) :=
  residueDigit P (P.isRational_iff_deg_eq_one.mpr hP) hπ o

theorem decomp (hP : P.deg = 1) {π : P.toValuationSubring} (hπ : Irreducible π)
    (w : ι →₀ P.toValuationSubring) (hw : w ≠ 0) :
    ∃ (k : ℕ) (d : K') (w' : ι →₀ P.toValuationSubring), d ≠ 0 ∧
      Psi F' B P w = algebraMap F F' (π : F) ^ k *
        (algebraMap K' F' d + algebraMap F F' (π : F) * Psi F' B P w') :=
  leadingTerm F' B P (P.isRational_iff_deg_eq_one.mpr hP) hπ w hw

end Decomp

section LinDisj

variable {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F']
  [Algebra K F] [Algebra K' F'] [Algebra K K'] [Algebra F F'] [Algebra K F']
  [IsScalarTower K K' F'] [IsScalarTower K F F'] [PerfectField K] [Algebra.IsAlgebraic K K']

theorem sum_ne_of_not_mem_span
    (hC : AlgebraicCurve.ConstantsAreBase K F)
    {ι : Type*} (c : ι → K') (s : Finset ι) (o : ι → F) (y : F)
    (hy : y ∉ Submodule.span K (Set.range o)) :
    ∑ j ∈ s, algebraMap K' F' (c j) * algebraMap F F' (o j) ≠ algebraMap F F' y :=
  outsideSpan (K := K) (F := F) (K' := K') (F' := F')
    (fun h => AlgebraicCurve.linearIndependent_algebraMap_of_constantsAreBase_of_isAlgebraic
      K F K' F' hC h) c s o y hy

end LinDisj

end RatPlaceExt

end Place_exists_comap_algebraMap_eq_of_constantFieldExtension_of_deg_eq_one_of_isAlgebraic
end AlgebraicCurves.Places.Proofs

namespace AlgebraicCurve.Place



open _root_.AlgebraicCurves.Places.Proofs in
open Place_exists_comap_algebraMap_eq_of_constantFieldExtension_of_deg_eq_one_of_isAlgebraic in
open AlgebraicCurve in
open RatPlaceExt ConstantFieldExtension in
theorem exists_comap_algebraMap_eq_of_constantFieldExtension_of_deg_eq_one_of_isAlgebraic
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra.IsAlgebraic K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F']
      [IsScalarTower K F F']
    [PerfectField K]
    (_hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F]
    (hC : AlgebraicCurve.ConstantsAreBase K F)
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (P : Place K F)
    (hP : P.deg = 1) :
    ∃ P' : Place K' F',
      P'.toValuationSubring.comap (algebraMap F F') = P.toValuationSubring ∧
      (∀ f : F, P'.ord (algebraMap F F' f) = P.ord f) ∧
      ∀ Q' : Place K' F',
        Q'.toValuationSubring.comap (algebraMap F F') = P.toValuationSubring → Q' = P' :=
  liftRational (K := K) (F := F) (K' := K') (F' := F')
    (fun h => AlgebraicCurve.linearIndependent_algebraMap_of_constantsAreBase_of_isAlgebraic
      K F K' F' hC h)
    hfg' hgen P (P.isRational_iff_deg_eq_one.mpr hP)

end AlgebraicCurve.Place
end ProofImplementation
