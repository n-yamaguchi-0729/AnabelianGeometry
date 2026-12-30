/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalDimensionOne
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.StandardExample
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Height-one localizations of regular rings

This file supplies the commutative-algebra entry point needed to apply the
existing DVR form of Abhyankar's lemma to a boundary component.

The hypotheses describe geometric source data: a regular affine domain and a
codimension-one prime.  No ramification, unramifiedness, or unit conclusion is
assumed.
-/

@[expose] public section

namespace EtaleFundamentalGroups

open IsLocalRing

universe u

variable (A : Type u) [CommRing A] [IsDomain A] [IsRegularRing A]

/--
The local ring of a regular affine domain at a height-one prime is a discrete
valuation ring.

This is the bridge from a codimension-one boundary component to the DVR input
of `TameAbhyankar.SGA1`.  Regularity supplies the cotangent-space dimension of
the local ring, while localization identifies its Krull dimension with the
height of the chosen prime.
-/
theorem isDiscreteValuationRing_localizationAtPrime_of_height_eq_one
    (P : Ideal A) [P.IsPrime] (hP : P.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  apply SchemeTheory.isDiscreteValuationRing_of_isRegularLocalRing_dimension_one
    (Localization.AtPrime P)
  calc
    ringKrullDim (Localization.AtPrime P) = (P.height : WithBot ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)
    _ = (1 : WithBot ℕ∞) :=
      congrArg (fun n : ℕ∞ ↦ (n : WithBot ℕ∞)) hP

/-- A prime parameter of a Noetherian domain defines a DVR with that
parameter as uniformizer at its generic point (Stacks 0EYF). -/
theorem localizationAtSpan_dvr_and_prime
    (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (t : R) (ht : Prime t) :
    let P := Ideal.span ({t} : Set R)
    let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime ht
    let V := Localization.AtPrime P
    IsDiscreteValuationRing V ∧ Prime (algebraMap R V t) := by
  intro P hP V
  have hmin : P ∈ P.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton P
  obtain ⟨_, hdvr, hπ⟩ := AlgebraicGeometry.isDiscreteValuationRing_of_mem_minimalPrimes
    (mem_nonZeroDivisors_iff_ne_zero.mpr ht.ne_zero) inferInstance hmin V
  exact ⟨hdvr, hπ.prime⟩

/-- Localizing a ring at a prime containing `q` does not change the residue
field at `q`. -/
noncomputable def localizationAtPrimeMapResidueFieldRingEquiv
    (P q : Ideal A) [P.IsPrime] [q.IsPrime] (hqP : q ≤ P) :
    letI : (q.map (algebraMap A (Localization.AtPrime P))).IsPrime :=
      Ideal.isPrime_map_of_isLocalizationAtPrime P hqP
    q.ResidueField ≃+*
      (q.map (algebraMap A (Localization.AtPrime P))).ResidueField := by
  let V := Localization.AtPrime P
  let qV := q.map (algebraMap A V)
  have hdisjoint : Disjoint ((P.primeCompl : Submonoid A) : Set A) (q : Set A) :=
    Set.disjoint_compl_left_iff_subset.mpr hqP
  letI : qV.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl V q
      inferInstance hdisjoint
  have hcomap : q = qV.comap (algebraMap A V) := by
    exact (IsLocalization.under_map_of_isPrime_disjoint
      P.primeCompl V (I := q) inferInstance hdisjoint).symm
  exact RingEquiv.ofBijective
    (Ideal.ResidueField.map q qV (algebraMap A V) hcomap)
    (RingHom.SurjectiveOnStalks.residueFieldMap_bijective
      (RingHom.surjectiveOnStalks_of_isLocalization P.primeCompl V)
      q qV hcomap)

end EtaleFundamentalGroups
