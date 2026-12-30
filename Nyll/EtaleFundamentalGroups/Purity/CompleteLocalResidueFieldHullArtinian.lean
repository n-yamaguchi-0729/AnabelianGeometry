/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.ModuleInjectiveHull
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import StacksFrontier.RingTheory.Dualizing.ResidueFieldHull.ChainConditions
import StacksFrontier.RingTheory.Dualizing.ResidueFieldHull.Endomorphisms

/-!
# Residue-field hulls over Noetherian local rings

Stacks identifies the endomorphism algebra with the completion. Only
the identification of scalars with elements of the original ring needs
completeness. The chain condition holds before completion.
-/

@[expose] public section

namespace EtaleFundamentalGroups.Purity

universe u

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

variable {E : Type u} [AddCommGroup E] [Module R E] [Module.Injective R E]

/-- Every endomorphism of an injective residue-field hull over a complete
Noetherian local ring is multiplication by an element of the ring. -/
theorem exists_smul_eq_of_completeLocal_residueFieldHull
    [IsAdicComplete (maximalIdeal R) R]
    (i : (R ⧸ maximalIdeal R) →ₗ[R] E) (hi : Function.Injective i)
    (hess : IsEssentialSubmodule (LinearMap.range i)) (f : E →ₗ[R] E) :
    ∃ a : R, ∀ z : E, f z = a • z := by
  have mono : CategoryTheory.Mono (ModuleCat.ofHom i) :=
    (ModuleCat.mono_iff_injective _).mpr hi
  let e := (Dualizing.endAlgEquivAdicCompletion R E (ModuleCat.ofHom i)
    (hull_of_essential_range i hess)).trans (AdicCompletion.ofAlgEquiv (maximalIdeal R)).symm
  have eq : f = algebraMap R (Module.End R E) (e f) := by
    apply e.injective
    rw [e.commutes, Algebra.algebraMap_self_apply]
  exact ⟨e f, fun z => LinearMap.congr_fun eq z⟩

/-- The residue-field hull is Artinian even without completeness. -/
theorem isArtinian_of_completeLocal_residueFieldHull
    (i : (R ⧸ maximalIdeal R) →ₗ[R] E) (hi : Function.Injective i)
    (hess : IsEssentialSubmodule (LinearMap.range i)) : IsArtinian R E := by
  have mono : CategoryTheory.Mono (ModuleCat.ofHom i) :=
    (ModuleCat.mono_iff_injective _).mpr hi
  exact @Dualizing.isArtinian_of_isInjectiveHull_residueField R _ _ _ E _ _
    (ModuleCat.ofHom i) mono
    (hull_of_essential_range i hess)

end EtaleFundamentalGroups.Purity
