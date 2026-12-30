/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Nyll.SchemeTheory.RingTheory.Descent.FaithfullyFlatModuleEqualizer
public import Nyll.SchemeTheory.RingTheory.AdicCompletion.FaithfullyFlat

/-!
# Module descent along maximal-adic completion

The maximal-adic completion of a Noetherian local ring is faithfully flat,
so the tensor-product equalizer recovers the original module.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open IsLocalRing
open scoped TensorProduct

universe u v

/-- Every module over a Noetherian local ring is recovered as the equalizer
of its two pullbacks from the maximal-adic completion to the double
completion.  This is the faithfully-flat equalizer input for formal gluing;
it does not assume that the source ring is complete. -/
noncomputable def maximalAdicCompletionModuleEqualizerEquiv
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    M ≃ₗ[R] LinearMap.eqLocus
      (tensorProductDescentLeft
        (R := R) (S := AdicCompletion (maximalIdeal R) R) (M := M))
      (tensorProductDescentRight
        (R := R) (S := AdicCompletion (maximalIdeal R) R) (M := M)) := by
  let : Module.FaithfullyFlat R
      (AdicCompletion (maximalIdeal R) R) :=
    IsLocalRing.faithfullyFlat_adicCompletion_maximalIdeal R
  exact tensorProductEqualizerEquiv

@[simp]
theorem maximalAdicCompletionModuleEqualizerEquiv_apply
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    (maximalAdicCompletionModuleEqualizerEquiv R M m :
        (AdicCompletion (maximalIdeal R) R) ⊗[R] M) =
      1 ⊗ₜ[R] m :=
  rfl

/-- If the original module is finite, then its explicit maximal-adic
completion equalizer is finite as an `R`-module. -/
theorem maximalAdicCompletionModuleEqualizer_finite
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite R (LinearMap.eqLocus
      (tensorProductDescentLeft
        (R := R) (S := AdicCompletion (maximalIdeal R) R) (M := M))
      (tensorProductDescentRight
        (R := R) (S := AdicCompletion (maximalIdeal R) R) (M := M))) :=
  Module.Finite.equiv (maximalAdicCompletionModuleEqualizerEquiv R M)

end EtaleFundamentalGroups

end
