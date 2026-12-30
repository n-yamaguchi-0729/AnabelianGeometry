/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Nyll.SchemeTheory.RingTheory.Dimension.IdealHeightAddKrullDimensionQuotientEqKrullDimension
public import Nyll.SchemeTheory.RingTheory.Localization.Fraction.PrimeFractionRing
public import Nyll.SchemeTheory.RingTheory.RegularLocal.PrimeChain

/-! # Localizations and coefficient fields of adjacent regular primes -/

public section

namespace SchemeTheory.RegularPrimeChain

open IsLocalRing
open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
open Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType.P2mDimFormula

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] {d : ℕ}
  (C : RegularPrimeChain R d) (i : Fin d)

local notation "P" => C.ideals i.castSucc
local notation "P'" => C.ideals i.succ
local notation "A" => (R ⧸ P)
local notation "q" => Ideal.Quotient.mk P

/-- The next prime, viewed in the quotient by the preceding prime. -/
def stepIdeal : Ideal A := Ideal.map q P'

/-- Pulling back the next prime from the quotient recovers its original ideal. -/
theorem stepIdeal_comap : (C.stepIdeal i).comap q = P' := by
  change (Ideal.map q P').comap q = P'
  rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  exact sup_eq_left.mpr (C.strictMono i.castSucc_lt_succ).le

instance stepIdeal_isPrime : (C.stepIdeal i).IsPrime := by
  let : Ideal.IsPrime P' := C.isPrime i.succ
  change (Ideal.map q P').IsPrime
  apply Ideal.map_isPrime_of_surjective (f := q) Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker]
  exact (C.strictMono i.castSucc_lt_succ).le

/-- The next prime is nonzero in the quotient by the preceding one. -/
theorem stepIdeal_ne_bot : C.stepIdeal i ≠ ⊥ := by
  intro h
  apply (C.strictMono i.castSucc_lt_succ).ne
  calc
    P = (⊥ : Ideal A).comap q := Ideal.mk_ker.symm
    _ = (C.stepIdeal i).comap q := congrArg (Ideal.comap q) h.symm
    _ = P' := C.stepIdeal_comap i

/-- The successive quotient identifies canonically with the quotient by
the later prime in the original ring. -/
noncomputable def stepQuotientEquiv : (A ⧸ C.stepIdeal i) ≃+* (R ⧸ P') := by
  let h := (C.strictMono i.castSucc_lt_succ).le
  let f := Ideal.Quotient.factor h
  have hker : RingHom.ker f = C.stepIdeal i :=
    (Ideal.ker_quotient_lift (Ideal.Quotient.mk P') (h.trans_eq Ideal.mk_ker.symm)).trans
      (congrArg (Ideal.map q) Ideal.mk_ker)
  exact (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.factor_surjective h))

/-- The adjacent step is a height-one prime of the preceding quotient. -/
theorem stepIdeal_height : (C.stepIdeal i).height = 1 := by
  let : IsRegularLocalRing A := C.regular i.castSucc
  let : IsDomain A := IsRegularLocalRing.isDomain A
  let n := d - i.val.succ
  have hdim : d - i.val = 1 + n := by
    have hi := i.isLt
    dsimp only [n, Nat.succ_eq_add_one]
    omega
  have hup : ((C.stepIdeal i).height : WithBot ℕ∞) + (n : ℕ) ≤ (1 + n : ℕ) := by
    have h := height_add_ringKrullDim_quotient_le (C.stepIdeal i)
    rw [ringKrullDim_eq_of_ringEquiv (C.stepQuotientEquiv i),
      C.dimension, C.dimension] at h
    change ((C.stepIdeal i).height : WithBot ℕ∞) + (n : ℕ) ≤ (d - i.val : ℕ) at h
    rwa [hdim] at h
  have hup' : (C.stepIdeal i).height + (n : ℕ∞) ≤ 1 + (n : ℕ∞) := by
    exact_mod_cast hup
  have hle : (C.stepIdeal i).height ≤ 1 :=
    (ENat.add_le_add_iff_right (ENat.natCast_ne_top n)).mp hup'
  have hge : 1 ≤ (C.stepIdeal i).height := Order.one_le_iff_ne_zero.mpr
    (fun h => C.stepIdeal_ne_bot i (Ideal.height_eq_zero_iff_eq_bot.mp h))
  exact le_antisymm hle hge

/-- The actual prime localization of the preceding quotient is a DVR. -/
theorem stepLocalization_isDiscreteValuationRing :
    let : IsDomain A := (Ideal.Quotient.isDomain_iff_prime P).mpr (C.isPrime i.castSucc)
    IsDiscreteValuationRing (Localization.AtPrime (C.stepIdeal i)) := by
  let : IsRegularLocalRing A := C.regular i.castSucc
  let : IsDomain A := IsRegularLocalRing.isDomain A
  let : IsRegularRing A :=
    by
      have crit := (IsLocalRing.isRegularRing_tfae (R := A)).out 1 3
      exact crit.mp inferInstance
  exact EtaleFundamentalGroups.isDiscreteValuationRing_localizationAtPrime_of_height_eq_one
    A (C.stepIdeal i) (C.stepIdeal_height i)

/-- The fraction field of the step localization is the residue field at
the preceding point, canonically over the preceding prime quotient. -/
noncomputable def stepFractionFieldEquiv :
    let : Ideal.IsPrime P := C.isPrime i.castSucc
    FractionRing (Localization.AtPrime (C.stepIdeal i)) ≃ₐ[A] Ideal.ResidueField P := by
  intro hPrime
  let : IsDomain A := (Ideal.Quotient.isDomain_iff_prime P).mpr (C.isPrime i.castSucc)
  let V := Localization.AtPrime (C.stepIdeal i)
  let : IsFractionRing A (FractionRing V) := isFractionRing_of_localizationAtPrime (C.stepIdeal i)
  let e : FractionRing A ≃ₐ[A] FractionRing V := FractionRing.algEquiv A (FractionRing V)
  exact e.symm.trans (FractionRing.algEquiv A (Ideal.ResidueField P))

/-- The residue field of the step localization is the residue field of
the later prime in the original ring. -/
noncomputable def stepResidueFieldEquiv :
    let : Ideal.IsPrime P' := C.isPrime i.succ
    ResidueField (Localization.AtPrime (C.stepIdeal i)) ≃+* Ideal.ResidueField P' := by
  intro hPrime
  let h := (C.stepIdeal_comap i).symm
  let f := Ideal.ResidueField.map P' (C.stepIdeal i) q h
  have hsurj : RingHom.SurjectiveOnStalks q :=
    RingHom.surjectiveOnStalks_of_surjective Ideal.Quotient.mk_surjective
  exact (RingEquiv.ofBijective f (hsurj.residueFieldMap_bijective P' (C.stepIdeal i) h)).symm

/-- The residue field equivalence preserves the original coefficient map. -/
theorem stepResidueFieldEquiv_algebraMap (r : R) :
    let : Ideal.IsPrime P' := C.isPrime i.succ
    C.stepResidueFieldEquiv i (algebraMap A (C.stepIdeal i).ResidueField (q r)) =
      algebraMap R (Ideal.ResidueField P') r := by
  intro hPrime
  apply (C.stepResidueFieldEquiv i).symm.injective
  rw [RingEquiv.symm_apply_apply]
  exact (Ideal.ResidueField.map_algebraMap P' (C.stepIdeal i) q (C.stepIdeal_comap i).symm r).symm

end SchemeTheory.RegularPrimeChain
