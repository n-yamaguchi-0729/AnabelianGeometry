/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FractionRing
public import Nyll.SchemeTheory.RingTheory.Henselian.AlgHomLiftEtale
import StacksFrontier.RingTheory.Henselian.Pair.Lifting.Algebra
import StacksFrontier.RingTheory.Smooth.LocusBaseChange

/-! # Henselian lifts uniform over an open of the parameter base -/

public section

noncomputable section

open PrimeSpectrum IsLocalRing
open scoped TensorProduct

universe u v

namespace Algebra

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Smoothness of the whole generic fibre gives a principal open on the
base over which every point of the parameter scheme is smooth. -/
theorem exists_basicOpen_subset_smoothLocus_of_generic
    (R K D : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing D] [Algebra R D] [FinitePresentation R D] [Smooth K (K ⊗[R] D)] :
    ∃ r : R, r ≠ 0 ∧ ∀ q : PrimeSpectrum D, algebraMap R D r ∉ q.asIdeal →
      q ∈ smoothLocus R D := by
  let M := Algebra.algebraMapSubmonoid D (nonZeroDivisors R)
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  have : IsLocalization M (K ⊗[R] D) :=
    IsLocalization.tensorRight (R := R) (S := D) (A := K) (nonZeroDivisors R)
  have hpre : comap (algebraMap D (K ⊗[R] D)) ⁻¹' smoothLocus R D = Set.univ := by
    rw [smoothLocus_comap_of_isPushout R D K (K ⊗[R] D), smoothLocus_eq_univ]
  obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus_ideal _).mp
    (isOpen_smoothLocus (R := R) (A := D)).isClosed_compl
  have hbad : ¬ Disjoint (I : Set D) M := by
    intro hd
    obtain ⟨q, hq, hIq, hdisj⟩ := I.exists_le_prime_disjoint M hd
    let x : PrimeSpectrum D := ⟨q, hq⟩
    have hx : x ∈ (smoothLocus R D)ᶜ := by
      rw [hI, mem_zeroLocus]
      exact hIq
    have hmem : x ∈ Set.range (comap (algebraMap D (K ⊗[R] D))) := by
      rw [localization_comap_range _ M]
      exact hdisj.symm
    obtain ⟨z, hz⟩ := hmem
    have hz' : z ∈ comap (algebraMap D (K ⊗[R] D)) ⁻¹' smoothLocus R D := by
      rw [hpre]
      exact Set.mem_univ _
    exact hx (hz ▸ (show comap (algebraMap D (K ⊗[R] D)) z ∈ smoothLocus R D from hz'))
  obtain ⟨_, hi, r, hr, rfl⟩ := Set.not_disjoint_iff.mp hbad
  refine ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr, fun q hq => ?_⟩
  by_contra hb
  have hmem : q ∈ (smoothLocus R D)ᶜ := hb
  rw [hI, mem_zeroLocus] at hmem
  exact hq (hmem hi)

attribute [local instance] RingHom.ker_isPrime

/-- A residue point smooth over the original parameter base lifts to any
henselian local ring over that same base. -/
theorem exists_ringHom_lift_of_isSmoothAt
    {R D : Type u} [CommRing R] [CommRing D] [Algebra R D] [FinitePresentation R D]
    {A : Type v} [CommRing A] [HenselianLocalRing A] (η : R →+* A)
    (φ : D →+* ResidueField A) (hφ : φ.comp (algebraMap R D) = (residue A).comp η)
    [IsSmoothAt R (RingHom.ker φ)] :
    ∃ ψ : D →+* A, ψ.comp (algebraMap R D) = η ∧ (residue A).comp ψ = φ := by
  let : Algebra R A := η.toAlgebra
  let f : D →ₐ[R] (A ⧸ maximalIdeal A) :=
    { φ with commutes' := fun r => DFunLike.congr_fun hφ r }
  obtain ⟨t, ht, hsmooth⟩ := IsSmoothAt.exists_notMem_smooth R (RingHom.ker φ)
  have hunit : ∀ y : Submonoid.powers t, IsUnit (f y) := by
    rintro ⟨y, n, rfl⟩
    rw [map_pow]
    have h : IsUnit (φ t) := isUnit_iff_ne_zero.mpr (fun e => ht (RingHom.mem_ker.mpr e))
    exact h.pow n
  let f' : Localization.Away t →ₐ[R] (A ⧸ maximalIdeal A) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers t) (f := f) hunit
  let j := IsScalarTower.toAlgHom R D (Localization.Away t)
  obtain ⟨ψ, hψ⟩ := exists_lift_of_smooth_of_henselianPair (R := R) (maximalIdeal A)
    (henselianPair_of_henselianRing A (maximalIdeal A)) f'
  refine ⟨(ψ.comp j).toRingHom, RingHom.ext fun r => (ψ.comp j).commutes r, ?_⟩
  have hres (d : D) : f' (j d) = f d :=
    IsLocalization.lift_eq (S := Localization.Away t) (g := f.toRingHom) hunit d
  exact RingHom.ext fun d => (DFunLike.congr_fun hψ (j d)).trans (hres d)

/-- Over a nonempty open, every point of the residue parameter scheme lifts
to the given henselian base, uniformly for all residue characteristics. -/
theorem exists_away_henselianParameterLifts
    (R K D : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CommRing D] [Algebra R D] [FiniteType R D]
    [Etale K (K ⊗[R] D)] :
    ∃ r : R, r ≠ 0 ∧
      ∀ {A : Type v} [CommRing A] [HenselianLocalRing A] (η : R →+* A), IsUnit (η r) →
      ∀ φ : D →+* ResidueField A, φ.comp (algebraMap R D) = (residue A).comp η →
      ∃ ψ : D →+* A, ψ.comp (algebraMap R D) = η ∧ (residue A).comp ψ = φ := by
  have : FinitePresentation R D := FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨r, hr, h⟩ := exists_basicOpen_subset_smoothLocus_of_generic R K D
  refine ⟨r, hr, ?_⟩
  intro A hA hlocal η hη φ hφ
  have hne : algebraMap R D r ∉ RingHom.ker φ := by
    rw [RingHom.mem_ker, ← RingHom.comp_apply, hφ]
    exact (hη.map (residue A)).ne_zero
  have : IsSmoothAt R (RingHom.ker φ) := h ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ hne
  exact exists_ringHom_lift_of_isSmoothAt η φ hφ

end Algebra
