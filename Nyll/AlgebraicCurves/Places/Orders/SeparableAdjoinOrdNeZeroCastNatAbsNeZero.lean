/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.IsAlgebraicAdjoinTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Relrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Unramified.Field

import Mathlib.RingTheory.Smooth.Field
import StacksFrontier.FieldTheory.FrobeniusDegree
import StacksFrontier.FieldTheory.SeparableCompositumFrobenius

/-! # An element with order prime to the characteristic is a separating coordinate -/

@[expose] public section

namespace AlgebraicCurve.Place

open IntermediateField

theorem isSeparable_adjoin_of_ord_ne_zero_of_cast_natAbs_ne_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : AlgebraicCurve.Place K F) {t : F} (ht : v.ord t ≠ 0) (htame : (((v.ord t).natAbs : ℕ) : K)
      ≠ 0) :
    Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F := by
  let E := K⟮t⟯
  have htr := v.transcendental_of_ord_ne_zero ht
  have : Algebra.IsAlgebraic E F := isAlgebraic_adjoin_of_transcendental x htr
  have htrF := trdeg_eq_one_of_transcendental_of_isAlgebraic_adjoin htr
  obtain ⟨p, hp⟩ := ExpChar.exists K
  have := hp
  cases hp with
  | zero =>
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    infer_instance
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have hnotPow (a : F) (ha : a ^ p = t) : False := by
      have hord : v.ord t = (p : ℤ) * v.ord a :=
        (congrArg v.ord ha).symm.trans (by simpa only [zpow_natCast] using v.ord_zpow a (p : ℤ))
      exact htame ((CharP.cast_eq_zero_iff K p _).mpr (Int.natCast_dvd.mp ⟨v.ord a, hord⟩))
    refine ⟨fun y => ?_⟩
    let M := E⟮y⟯
    have : FiniteDimensional E M :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    have : Algebra.IsAlgebraic M F := Algebra.IsAlgebraic.tower_top (K := E) M
    have : IsScalarTower K M F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have htrM : Algebra.trdeg K M = 1 := by
      have h := trdeg_add_eq K M (A := F)
      rwa [trdeg_eq_zero (R := M) (A := F), add_zero, htrF] at h
    have : Finite ({t} : Set F) := (Set.finite_singleton t).to_subtype
    have : Algebra.EssFiniteType K M := Algebra.EssFiniteType.comp K E M
    have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
    have : ExpChar M p := .prime hp
    have hdeg : Module.finrank (compositumFrobenius K M p) M = p := by
      rw [finrank_compositumFrobenius_eq_pow_trdeg, htrM, Cardinal.one_toNat, pow_one]
    let τ : E := ⟨t, mem_adjoin_simple_self K t⟩
    have htM : algebraMap E M τ ∉ compositumFrobenius K M p := by
      rw [compositumFrobenius_eq_fieldRange_frobenius K M p]
      rintro ⟨a, ha⟩
      have hpow := congrArg (algebraMap M F) ha
      change algebraMap M F (frobenius M p a) = t at hpow
      exact hnotPow (algebraMap M F a) (by simpa only [frobenius_def, map_pow] using hpow)
    have : Algebra.IsSeparable E M := isSeparable_of_notMem_compositumFrobenius p hdeg
      (fun a => ⟨algebraMap K E a, (IsScalarTower.algebraMap_apply K E M a).symm⟩) htM
    exact isSeparable_of_mem_isSeparable E F (mem_adjoin_simple_self E y)

end AlgebraicCurve.Place
