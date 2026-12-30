/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Field

/-!
# Generic finiteness of an étale map between integral affine schemes

The extension of fraction fields is finite by formal unramifiedness.
Clearing the denominators of a finite family of algebra generators then
gives a single nonzero element of the base away from which the whole
algebra is finite.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open TensorProduct

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [IsDomain R]

/-- A dominant formally unramified map of domains essentially of finite
type induces an algebraic extension. -/
theorem isAlgebraic_of_formallyUnramified [IsDomain S] [Module.IsTorsionFree R S]
    [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S] :
    Algebra.IsAlgebraic R S := by
  have : Module.IsTorsionFree R (FractionRing S) := Module.IsTorsionFree.trans S
  let := FractionRing.liftAlgebra R (FractionRing S)
  have := FractionRing.isScalarTower_liftAlgebra R (FractionRing S)
  have := Algebra.FormallyUnramified.comp R S (FractionRing S)
  have := Algebra.EssFiniteType.comp R S (FractionRing S)
  have := Algebra.FormallyUnramified.of_restrictScalars R (FractionRing R) (FractionRing S)
  have := Algebra.EssFiniteType.of_comp R (FractionRing R) (FractionRing S)
  have := Algebra.FormallyUnramified.finite_of_free (FractionRing R) (FractionRing S)
  exact (IsFractionRing.isAlgebraic_iff' R S (FractionRing S)).mpr
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing R) |>.mpr inferInstance)

omit [IsDomain R] in
private theorem integral_generator_after_baseChange {A : Type*} [CommRing A] [Algebra R A]
    {x : S} {c : R} (hc : IsUnit (algebraMap R A c)) (hx : IsIntegral R (c • x)) :
    IsIntegral A ((1 : A) ⊗ₜ[R] x) := by
  let i : S →ₐ[R] A ⊗[R] S := Algebra.TensorProduct.includeRight
  have hi : IsIntegral A (i (c • x)) := (hx.map i).tower_top
  obtain ⟨u, hu⟩ := hc
  rw [map_smul, ← IsScalarTower.algebraMap_smul A, ← hu] at hi
  have h := hi.smul (↑u⁻¹ : A)
  rw [smul_smul, Units.inv_mul, one_smul] at h
  exact h

/-- Any finite type algebraic algebra over a domain becomes module
finite after inverting a single nonzero element of the base. -/
theorem exists_finite_baseChange_away [Algebra.FiniteType R S] [Algebra.IsAlgebraic R S] :
    ∃ r : R, r ≠ 0 ∧ Module.Finite (Localization.Away r) (Localization.Away r ⊗[R] S) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := S)
  choose d hd hi using fun x : S ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := R) x).exists_integral_multiple
  let r := ∏ x ∈ s, d x
  let A := Localization.Away r
  refine ⟨r, Finset.prod_ne_zero_iff.mpr fun x _ ↦ hd x, ?_⟩
  have hgen := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := A) _ hs
  have hfg : (Algebra.adjoin A ((fun x ↦ (1 : A) ⊗ₜ[R] x) '' (s : Set S))).toSubmodule.FG := by
    apply fg_adjoin_of_finite (s.finite_toSet.image _)
    rintro _ ⟨x, hx, rfl⟩
    apply integral_generator_after_baseChange R S _ (hi x)
    exact isUnit_of_dvd_unit (map_dvd (algebraMap R A) (Finset.dvd_prod_of_mem d hx))
      (IsLocalization.Away.algebraMap_isUnit r)
  rw [hgen] at hfg
  exact ⟨hfg⟩

/-- An étale map between domains becomes finite on a nonempty principal
open subset of the base. -/
theorem exists_finite_baseChange_away_of_etale [IsDomain S] [Algebra.Etale R S] :
    ∃ r : R, r ≠ 0 ∧ Module.Finite (Localization.Away r) (Localization.Away r ⊗[R] S) := by
  have := isAlgebraic_of_formallyUnramified R S
  exact exists_finite_baseChange_away R S

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
