/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.Submodule
import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE

/-!
# Height-one localizations of Noetherian normal domains

A height-one localization of a Noetherian integrally closed domain is a
one-dimensional normal Noetherian local domain, hence a DVR.  This is the
form needed for height-one primes in finite normalizations; no regularity of
the unlocalized normalization is required.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open IsLocalRing

universe u

/-- A height-one localization of a Noetherian normal domain is a DVR. -/
theorem
    isDiscreteValuationRing_localizationAtPrime_of_normal_noetherian_height_one
    {S : Type u} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    [IsIntegrallyClosed S]
    (q : Ideal S) [q.IsPrime] (hqHeight : q.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime q) := by
  let V := Localization.AtPrime q
  let : IsNoetherianRing V :=
    IsLocalization.isNoetherianRing q.primeCompl V inferInstance
  let : IsIntegrallyClosed V :=
    isIntegrallyClosed_of_isLocalization
      V q.primeCompl q.primeCompl_le_nonZeroDivisors
  have hdim : ringKrullDim V = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q V, hqHeight, WithBot.coe_one]
  have h : IsNoetherianRing V ∧ IsLocalRing V ∧ IsDomain V ∧ IsIntegrallyClosed V ∧
      ringKrullDim V = 1 := ⟨inferInstance, inferInstance, inferInstance, inferInstance, hdim⟩
  obtain ⟨_, hdvr⟩ := ((isDiscreteValuationRing_tfae V).out 5 1).mp h
  exact hdvr

end EtaleFundamentalGroups

end
