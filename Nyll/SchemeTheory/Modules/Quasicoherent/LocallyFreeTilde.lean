/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Transport
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildePullback
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.Finite
import StacksFrontier.RingTheory.Module.LocallyFree.SheafBridge
import StacksFrontier.RingTheory.Module.LocallyFree.FiniteProjective
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Constant fibre rank on an affine scheme

Construct a generating set of denominators by testing at maximal ideals.
The Stacks sheaf bridge converts this algebraic rank condition to local
free restrictions, which we transport to the pullback convention.
-/

@[expose] public section

open CategoryTheory TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

private theorem basisAwayOfConstantRank {R : CommRingCat.{u}} (P : ModuleCat.{u} R)
    [Module.Finite R P] [Module.Projective R P] (n : ℕ)
    (rank : ∀ (K : Type u) [Field K] [Algebra R K], Module.finrank K (K ⊗[R] P) = n) :
    Module.IsFiniteLocallyFreeOfRank R P n := by
  let good (r : R) := Nonempty (Module.Basis (Fin n) (Localization.Away r)
    (LocalizedModule.Away r P))
  have near (m : Ideal R) (hm : m.IsMaximal) : ∃ r ∉ m, good r := by
    let A := Localization.AtPrime m
    let K := m.ResidueField
    have : Module.FinitePresentation R P := Module.finitePresentation_of_projective R P
    have : Module.Free A (A ⊗[R] P) := Module.free_of_flat_of_isLocalRing
    obtain ⟨r, hr, free, size⟩ :=
      Module.FinitePresentation.exists_free_localizedModule_powers m.primeCompl
        (TensorProduct.mk R A P 1) A
    let φ : Localization.Away r →+* A :=
      IsLocalization.Away.lift r (g := algebraMap R A)
        (IsLocalization.map_units (M := m.primeCompl) A ⟨r, hr⟩)
    have : Nontrivial (Localization.Away r) := φ.domain_nontrivial
    have dim : Module.finrank A (A ⊗[R] P) = n :=
      (Module.finrank_baseChange (R := K) (S := A) (M' := A ⊗[R] P)).symm.trans
        ((AlgebraTensorModule.cancelBaseChange R A K K P).finrank_eq.trans (rank K))
    exact ⟨r, hr, ⟨Module.finBasisOfFinrankEq (Localization.Away r)
      (LocalizedModule.Away r P) (size.trans dim)⟩⟩
  obtain ⟨s, spans, bases⟩ :=
    Stacks.LocallyFree.FiniteProjective.exists_span_eq_top_of_forall_maximal good near
  refine ⟨s, Subtype.val, ?_, fun r => bases r r.property⟩
  rw [Subtype.range_coe_subtype]
  exact spans

theorem isLocallyFreeOfRank_tilde {R : CommRingCat.{u}} (P : ModuleCat.{u} R)
    [Module.Finite R P] [Module.Projective R P] (n : ℕ)
    (hrk : ∀ (K : Type u) [Field K] [Algebra R K], Module.finrank K (K ⊗[R] P) = n) :
    IsLocallyFreeOfRank n (tilde P) := by
  have localModels := (tilde_isFiniteLocallyFreeOfRank_iff R P n).mpr
    (basisAwayOfConstantRank P n hrk)
  refine ⟨fun x => ?_⟩
  obtain ⟨U, member, iso⟩ := localModels x
  exact ⟨U, member, iso.map fun e => (restrictFunctorIsoPullback U.ι).symm.app (tilde P) ≪≫ e⟩

end AlgebraicGeometry.Scheme.Modules
