/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.RingTheory.RegularLocalRing.MaximalCohenMacaulay
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization

/-!
# A prescribed first parameter in dimension two

In a two-dimensional regular local ring, an element whose cotangent class is
nonzero can be completed to a minimal pair of generators of the maximal
ideal.  If the prescribed element is prime, the resulting pair is a regular
sequence.

The localization theorem at the end obtains the local dimension directly
from regularity and the height of the source prime.  The only extra datum it
needs is the geometric transversality statement that the prescribed local
equation does not lie in the square of the localized maximal ideal.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open IsLocalRing
open RingTheory.Sequence

universe u

/-- Complete a regular hypersurface equation to a minimal generating pair.
The codimension equation specifies the length of the extension in Stacks. -/
theorem exists_regular_pair_of_regular_hypersurface
    {R : Type u} [CommRing R] [IsRegularLocalRing R] {x : R}
    (hq : IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)))
    (hcodim : ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) + 1 = ringKrullDim R)
    (hdim : ringKrullDim R = ((2 : ℕ∞) : WithBot ℕ∞)) :
    ∃ y : R, IsRegular R [x, y] ∧ Ideal.ofList [x, y] = maximalIdeal R := by
  obtain ⟨ts, hsys, hgen⟩ :=
    IsRegularLocalRing.exists_isSystemOfParameters_append_of_isRegularLocalRing_quotient
      (fs := [x]) (by rw [Ideal.ofList_singleton]; exact hq)
      (by rw [Ideal.ofList_singleton, List.length_singleton, Nat.cast_one]; exact hcodim)
  have hlen : ([x] ++ ts).length = 2 := by
    have h := hsys.2.symm.trans hdim
    exact_mod_cast h
  have hspan : ([x] ++ ts).length = (maximalIdeal R).spanFinrank := by
    have h := hsys.2.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
    exact_mod_cast h
  have hreg :=
    ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      R).1 _ hgen hspan).1
  rw [List.length_append, List.length_singleton] at hlen
  rcases ts with _ | ⟨y, ts⟩
  · simp only [List.length_nil] at hlen
    omega
  rcases ts with _ | ⟨z, ts⟩
  · exact ⟨y, hreg, hgen⟩
  · simp only [List.length_cons] at hlen
    omega

/-- In cotangent dimension two, a prime element with nonzero cotangent class
can be completed to a regular pair generating the maximal ideal. -/
theorem exists_regular_pair_of_finrank_cotangentSpace_eq_two
    {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R]
    (hfin : Module.finrank (ResidueField R) (CotangentSpace R) = 2)
    {x : R} (hxPrime : Prime x) (hxMem : x ∈ maximalIdeal R)
    (hxSq : x ∉ maximalIdeal R ^ 2) :
    ∃ y : R, IsRegular R [x, y] ∧
      Ideal.ofList [x, y] = maximalIdeal R := by
  let I : Ideal R := Ideal.span {x}
  let : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hxPrime
  have hlt : I < maximalIdeal R := by
    refine lt_of_le_of_ne ((maximalIdeal R).span_singleton_le_iff_mem.mpr hxMem) ?_
    intro heq
    have hprincipal : (maximalIdeal R).IsPrincipal := ⟨x, heq.symm⟩
    have hle := IsLocalRing.finrank_cotangentSpace_le_one_iff.mpr hprincipal
    omega
  have hheight : I.height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hxPrime.ne_zero) hxPrime.not_isUnit
  have htwo : 2 ≤ (maximalIdeal R).height := by
    have h := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
    rw [hheight] at h
    simpa only [one_add_one_eq_two] using (ENat.add_one_le_iff ENat.one_ne_top).mpr h
  have hspan : (maximalIdeal R).spanFinrank = 2 := by
    rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hfin]
  let : IsRegularLocalRing R := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hspan, ← maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.mpr htwo
  have hdim : ringKrullDim R = ((2 : ℕ∞) : WithBot ℕ∞) := by
    have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
    rw [hspan] at h
    exact_mod_cast h
  obtain ⟨hq, hcodim⟩ := quotient_isRegularLocalRing R x hxMem hxSq
  exact exists_regular_pair_of_regular_hypersurface hq hcodim hdim

/-- At a height-two prime of a regular domain, a transverse equation
extends to a regular pair of parameters in the local ring. -/
theorem exists_regular_pair_localizationAtPrime_of_height_eq_two
    {A : Type u} [CommRing A] [IsDomain A] [IsRegularRing A]
    (P : Ideal A) [P.IsPrime] (hP : P.height = 2)
    {t : A} (htMem : t ∈ P)
    (htSq : algebraMap A (Localization.AtPrime P) t ∉
      maximalIdeal (Localization.AtPrime P) ^ 2) :
    ∃ y : Localization.AtPrime P,
      IsRegular (Localization.AtPrime P)
        [algebraMap A (Localization.AtPrime P) t, y] ∧
      Ideal.ofList [algebraMap A (Localization.AtPrime P) t, y] =
        maximalIdeal (Localization.AtPrime P) := by
  let R := Localization.AtPrime P
  have hdim : ringKrullDim R = ((2 : ℕ∞) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P R, hP]
  have htLocalMem : algebraMap A R t ∈ maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R P t).mpr htMem
  obtain ⟨hq, hcodim⟩ := quotient_isRegularLocalRing R _ htLocalMem htSq
  exact exists_regular_pair_of_regular_hypersurface hq hcodim hdim

end EtaleFundamentalGroups

end
