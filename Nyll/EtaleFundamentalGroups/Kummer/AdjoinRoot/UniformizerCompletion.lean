/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.AdicCompletion.FiniteBaseChange
public import Nyll.EtaleFundamentalGroups.Completions.StandardDVF.CompletionAdic
public import Nyll.EtaleFundamentalGroups.Kummer.LocalGeometry.HeightOne.RootCompletionBaseChange
public import Nyll.EtaleFundamentalGroups.Kummer.Radicals.Explicit
public import Nyll.EtaleFundamentalGroups.Kummer.SelectedRoot.Prime.Basic
public import Nyll.EtaleFundamentalGroups.Kummer.UnitAbsorption.HigherRadical
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The actual completion of a uniformizer root over an arbitrary DVR

Let `W = V[X] / (X ^ n - π)`, where `π` is a uniformizer of the DVR `V`.
The standard completion of `W` is canonically the same root ring formed
over the standard completion of `V`. The comparison fixes `W`, through
the original completion base-change map.

Stacks 07N9 identifies finite local base change with the completion of
the extension. We transport this identification to the valuation subrings
of the completed fraction fields.

This comparison is used to descend the local ramification removal in
Stacks Project, Proposition 58.30.2, https://stacks.math.columbia.edu/tag/0C0Q.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe u v

/-- For a finite extension of DVRs, Stacks 07N9 identifies completed base change
with the standard completion. -/
def standardDVRCompletionTensorRightEquiv
    (V : Type u) (K : Type v) (W : Type u)
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Algebra V W] [Module.Finite V W] :
    let What := standardDVFCompletionValuationSubring W (FractionRing W)
    let : Algebra W What :=
      standardDVFCompletionValuationSubringAlgebra W (FractionRing W)
    let Vhat := standardDVFCompletionValuationSubring V K
    let : Algebra V Vhat := standardDVFCompletionValuationSubringAlgebra V K
    let : Algebra W (Vhat ⊗[V] W) := Algebra.TensorProduct.rightAlgebra
    What ≃ₐ[W] Vhat ⊗[V] W := by
  intro What aWWhat Vhat aVVhat aWT
  let I := IsLocalRing.maximalIdeal V
  let J := IsLocalRing.maximalIdeal W
  have : Algebra.IsIntegral V W := Algebra.IsIntegral.of_finite V W
  have : IsLocalHom (algebraMap V W) := by
    apply (IsLocalRing.isLocalHom_iff_comap_closedPoint (algebraMap V W)).mpr
    apply PrimeSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under V J)
  let eLocal := (AdicCompletion.nonempty_algEquiv_tensorProduct_of_isLocalRing V W).some
  let eBase : AdicCompletion I V ≃ₐ[V] Vhat :=
    standardDVRAdicCompletionEquivCompletionValuationSubring V K
  let T := Vhat ⊗[V] W
  let T₀ := AdicCompletion I V ⊗[V] W
  let : Algebra W T₀ := Algebra.TensorProduct.rightAlgebra
  let eTensor₀ : T ≃ₐ[V] T₀ :=
    Algebra.TensorProduct.congr eBase.symm (AlgEquiv.refl : W ≃ₐ[V] W)
  let eTensor : T ≃ₐ[W] T₀ :=
    AlgEquiv.ofCommutes (R := W) eTensor₀.toRingEquiv (fun w ↦ by
      change (Algebra.TensorProduct.congr eBase.symm
        (AlgEquiv.refl : W ≃ₐ[V] W)) (1 ⊗ₜ[V] w) = 1 ⊗ₜ[V] w
      rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      simp only [map_one, AlgEquiv.refl_toAlgHom, AlgHom.id_apply])
  let eActual : AdicCompletion J W ≃ₐ[W] What :=
    standardDVRAdicCompletionEquivCompletionValuationSubring W (FractionRing W)
  exact ((eActual.symm.trans eLocal.symm).trans
    (Algebra.TensorProduct.commRight V W (AdicCompletion I V))).trans eTensor.symm

/-- The standard completion of the actual root DVR agrees, over that DVR,
with the root ring over the completed base. -/
def uniformizerRootStandardCompletionAlgEquiv
    (V : Type u) (K : Type v)
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    (n : ℕ) (hn : 0 < n) (π : V) (hπ : Prime π) :
    let W := AdjoinRoot (X ^ n - C π)
    let : IsDomain W := isDomain_adjoinRoot_X_pow_sub_C_of_prime hn π hπ
    let : IsDiscreteValuationRing W :=
      isDiscreteValuationRing_adjoinRoot_X_pow_sub_C_of_prime hn π hπ
    let What := standardDVFCompletionValuationSubring W (FractionRing W)
    let : Algebra W What :=
      standardDVFCompletionValuationSubringAlgebra W (FractionRing W)
    let Vhat := standardDVFCompletionValuationSubring V K
    let : Algebra V Vhat := standardDVFCompletionValuationSubringAlgebra V K
    let Rhat := AdjoinRoot
      (X ^ n - C (standardDVRCompletionValuationSubringElement V K π))
    let : Algebra W Rhat := rootBaseChangeRootAlgebra V Vhat n π
    What ≃ₐ[W] Rhat := by
  intro W hDomainW hDvrW What aWWhat Vhat aVVhat Rhat aWRhat
  have : Module.Finite V W :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite _ _ π _ ⟨hn.ne'⟩
  let T := Vhat ⊗[V] W
  let : Algebra W T := Algebra.TensorProduct.rightAlgebra
  let eCompletion : T ≃ₐ[W] Rhat :=
    AlgEquiv.ofCommutes (rootBaseChangeAlgEquiv V Vhat n π).toRingEquiv fun _ ↦ rfl
  exact (standardDVRCompletionTensorRightEquiv V K W).trans eCompletion

end EtaleFundamentalGroups.Kummer
