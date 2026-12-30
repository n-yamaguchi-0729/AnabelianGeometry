/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import StacksFrontier.RingTheory.AdicCompletion.Flat.LimitExactness

/-! Faithful flatness of local completion. -/

@[expose] public section

/-- Completion at the maximal ideal of a Noetherian local ring is faithfully flat. -/
theorem IsLocalRing.faithfullyFlat_adicCompletion_maximalIdeal (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    Module.FaithfullyFlat R (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
  AdicCompletion.faithfullyFlat_of_le_ringJacobson _ (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge

theorem IsLocalRing.comap_map_adicCompletion_eq
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R) :
    (I.map (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R))).comap
      (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)) = I := by
  let : Module.FaithfullyFlat R (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    IsLocalRing.faithfullyFlat_adicCompletion_maximalIdeal R
  exact Ideal.comap_map_eq_self_of_faithfullyFlat I

theorem Ideal.comap_map_adicCompletion_eq_of_isNoetherianRing
    {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (𝔞 : Ideal S) :
    (𝔞.map (algebraMap S (AdicCompletion (IsLocalRing.maximalIdeal S) S))).comap
        (algebraMap S (AdicCompletion (IsLocalRing.maximalIdeal S) S)) = 𝔞 :=
  IsLocalRing.comap_map_adicCompletion_eq 𝔞
