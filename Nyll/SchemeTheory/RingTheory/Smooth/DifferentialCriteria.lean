/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.RingHom.Surjective
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Set
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.Transcendence
public import Nyll.SchemeTheory.RingTheory.RegularLocal.Ascent
public import Nyll.SchemeTheory.RingTheory.AlgebraNeZeroAlgebraicIndependentIsIntegralPowSmul
public import StacksFrontier.RingTheory.Smooth.Normal
import StacksFrontier.RingTheory.GeometricallyReduced.SmoothLocus
import StacksFrontier.RingTheory.FormallySmooth.Field
import StacksFrontier.RingTheory.MinimalPrimes.Reduced
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SmoothAtPoint
import StacksFrontier.AlgebraicGeometry.Morphisms.SmoothSourceLocality
import StacksFrontier.AlgebraicGeometry.Smooth.SmoothAtSpec

/-!
# Differential criteria for smoothness

These criteria control generic transcendence degree, kernels of smooth quotients,
  the smooth free locus,
and descent along smooth morphisms.
-/

@[expose] public section

section
open AbelianVarieties.NOSProofs.TensorTranscendence.TensorPrimes

universe u v

/-- Normalization supplies one denominator valid simultaneously for the
algebraicity bounds at every specialization where it survives. -/
theorem Algebra.FiniteType.exists_notMem_under_forall_trdeg_quotient_le
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (𝔮 : Ideal B) [𝔮.IsPrime] :
    ∃ s : A, s ∉ 𝔮.under A ∧ ∀ (𝔔 : Ideal B) [𝔔.IsPrime], 𝔮 ≤ 𝔔 → s ∉ 𝔔.under A →
      Algebra.trdeg (A ⧸ 𝔔.under A) (B ⧸ 𝔔) ≤ Algebra.trdeg (A ⧸ 𝔮.under A) (B ⧸ 𝔮) := by
  obtain ⟨r, hr, d, z, hz, integral⟩ :=
    Algebra.exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType
      (R := A ⧸ 𝔮.under A) (C := B ⧸ 𝔮)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨s, mt Ideal.Quotient.eq_zero_iff_mem.mpr hr, ?_⟩
  intro Q _ hQ hs
  let f := Ideal.Quotient.factor (show 𝔮.under A ≤ Q.under A from Ideal.comap_mono hQ)
  let g := Ideal.Quotient.factor hQ
  have square (x : A ⧸ 𝔮.under A) :
      g (algebraMap (A ⧸ 𝔮.under A) (B ⧸ 𝔮) x) =
        algebraMap (A ⧸ Q.under A) (B ⧸ Q) (f x) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have survives : f (Ideal.Quotient.mk (𝔮.under A) s) ≠ 0 :=
    show Ideal.Quotient.mk (Q.under A) s ≠ 0 from mt Ideal.Quotient.eq_zero_iff_mem.mp hs
  let w := g ∘ z
  have : Algebra.IsAlgebraic (Algebra.adjoin (A ⧸ Q.under A) (Set.range w)) (B ⧸ Q) :=
    ⟨fun x => isAlgebraic_quotient_of_noether f g square
      (Ideal.Quotient.factor_surjective hQ) z _ survives integral x trivial⟩
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk (A ⧸ Q.under A) (Set.range w)).trans
    (le_trans (b := (d : Cardinal.{v})) ?_ ?_)
  · simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] using
      Cardinal.mk_range_le_lift (f := w)
  · simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] using
      hz.lift_cardinalMk_le_trdeg

end

section

open TensorProduct KaehlerDifferential

universe u

/-- A surjection to a projective module is injective if the closed fibre
of the source has no more generators than that of the target. -/
private theorem injective_of_small_closed_fibre {S M N : Type*} [CommRing S] [IsLocalRing S]
    [AddCommGroup M] [Module S M] [Module.Finite S M]
    [AddCommGroup N] [Module S N] [Module.Projective S N]
    (f : M →ₗ[S] N) (hf : Function.Surjective f)
    (dim : Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField S ⊗[S] M) ≤
      Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField S ⊗[S] N)) :
    Function.Injective f := by
  let K := IsLocalRing.ResidueField S
  obtain ⟨j, hj⟩ := Module.projective_lifting_property f LinearMap.id hf
  have inj : Function.Injective (f.baseChange K) := by
    have hd := LinearMap.finrank_range_add_finrank_ker (f.baseChange K)
    rw [LinearMap.range_eq_top.mpr (LinearMap.baseChange_surjective K hf), finrank_top] at hd
    rw [← LinearMap.ker_eq_bot]
    apply Submodule.finrank_eq_zero.mp
    have bound := hd.le.trans dim
    dsimp only [K] at *
    omega
  have onto : Function.Surjective (j.baseChange K) := by
    intro x
    refine ⟨f.baseChange K x, inj ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hj, LinearMap.baseChange_id,
      LinearMap.id_apply]
  have full : Function.Surjective j := by
    let I := IsLocalRing.maximalIdeal S
    apply LinearMap.surjective_of_surjective_comp_mkQ j I
      (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge
    let e := TensorProduct.quotTensorEquivQuotSMul M I
    have h : Function.Surjective (algebraMap S K) := Ideal.Quotient.mk_surjective
    intro x
    obtain ⟨n, hn⟩ := ((e.surjective.comp onto).comp (TensorProduct.mk_surjective S N K h)) x
    change e (j.baseChange K ((1 : K) ⊗ₜ[S] n)) = x at hn
    rw [LinearMap.baseChange_tmul] at hn
    exact ⟨n, (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I (j n)).symm.trans hn⟩
  intro x y h
  obtain ⟨a, rfl⟩ := full x
  obtain ⟨b, rfl⟩ := full y
  change (f.comp j) a = (f.comp j) b at h
  rw [hj, LinearMap.id_apply, LinearMap.id_apply] at h
  exact congrArg j h

/-- For a formally smooth target, Jacobi–Zariski detects formal smoothness
of a quotient directly. No smoothness assumption on the source is needed. -/
theorem Algebra.ker_algebraMap_eq_bot_of_formallySmooth_of_finrank_le
    {k P S : Type u} [CommRing k] [CommRing P] [CommRing S] [IsLocalRing P] [IsLocalRing S]
        [IsNoetherianRing P]
    [Algebra k P] [Algebra k S] [Algebra P S] [IsScalarTower k P S]
    [Algebra.FormallySmooth k S] [Module.Finite P Ω[P⁄k]]
    (hPS : Function.Surjective (algebraMap P S))
    (hrank : Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField S ⊗[S] (S ⊗[P]
        Ω[P⁄k])) ≤
      Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField S ⊗[S] Ω[S⁄k])) :
    RingHom.ker (algebraMap P S) = ⊥ := by
  have hinj := injective_of_small_closed_fibre (mapBaseChange k P S)
    (mapBaseChange_surjective k P S hPS) hrank
  have vanish (x : Algebra.H1Cotangent P S) : x = 0 := by
    have hx : Algebra.H1Cotangent.δ k P S x = 0 := by
      apply hinj
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange k P S _).mpr ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ k P S x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  have : Algebra.FormallyUnramified P S :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId P S) hPS
  have : Module.Free S Ω[S⁄P] := Module.Free.of_subsingleton _ _
  have smooth : Algebra.FormallySmooth P S :=
    ⟨inferInstance, ⟨fun x y => (vanish x).trans (vanish y).symm⟩⟩
  have idem := (Algebra.FormallySmooth.iff_of_surjective hPS).mp smooth
  let I := RingHom.ker (algebraMap P S)
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson I I (IsNoetherian.noetherian I)
  · rw [Ideal.smul_eq_mul]
    exact (show I * I = I from idem).ge
  · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)

end

section


universe u

open TensorProduct

/-- The test fields may be larger than the residue fields. Geometric
reducedness descends along each embedding and is detected on the dense
family, so Stacks gives smoothness at every minimal prime. -/
theorem Algebra.isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]
    (S : Set (PrimeSpectrum B))
    (hdense : ∀ g : B, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Algebra.FormallySmooth k K ∧ Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K))
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B) :
    Algebra.IsSmoothAt k 𝔮 := by
  have : Algebra.IsGeometricallyReduced k B := by
    apply Algebra.isGeometricallyReduced_of_dense_residueFields S hdense
    intro x hx
    obtain ⟨K, fieldK, algK, smooth, ⟨i⟩⟩ := hsep x hx
    have : Algebra.IsGeometricallyReduced k K :=
      ((Algebra.isTranscendentalSeparable_of_charZero_and_tfae k K).2.out 6 3).mp smooth
    exact Algebra.IsGeometricallyReduced.of_injective i i.toRingHom.injective
  exact Algebra.isSmoothAt_of_mem_minimalPrimes k B 𝔮 h𝔮

/-- The open intersection of the smooth and free loci contains every
generic point. The module need only be finitely presented. -/
theorem Algebra.isOpen_setOf_isSmoothAt_and_mem_freeLocus_and_minimalPrimes_subset
    {k : Type u} [Field k] {A : Type u} [CommRing A] (M : Type u) [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] (J : Ideal A)
    [Algebra k (A ⧸ J)] [Algebra.FiniteType k (A ⧸ J)] [IsReduced (A ⧸ J)]
    (S : Set (PrimeSpectrum (A ⧸ J)))
    (hdense : ∀ g : A ⧸ J, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Algebra.FormallySmooth k K ∧ Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K)) :
    IsOpen {𝔮 : PrimeSpectrum (A ⧸ J) | Algebra.IsSmoothAt k 𝔮.asIdeal ∧
      𝔮 ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M)} ∧
    ∀ 𝔮 : PrimeSpectrum (A ⧸ J), 𝔮.asIdeal ∈ minimalPrimes (A ⧸ J) →
      Algebra.IsSmoothAt k 𝔮.asIdeal ∧ 𝔮 ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M) := by
  have : Algebra.FinitePresentation k (A ⧸ J) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  constructor
  · change IsOpen (Algebra.smoothLocus k (A ⧸ J) ∩
      Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M))
    exact Algebra.isOpen_smoothLocus.inter Module.isOpen_freeLocus
  · intro q hq
    refine ⟨Algebra.isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField
      S hdense hsep q.asIdeal hq, ?_⟩
    rw [Module.mem_freeLocus]
    let : Field (Localization.AtPrime q.asIdeal) :=
      (isField_localizationAtPrime_of_minimal (A ⧸ J) q.asIdeal hq).toField
    exact Module.Free.of_divisionRing (Localization.AtPrime q.asIdeal) _

end

section


namespace AbelianVarieties.NOSProofs.SmoothDescent

universe u

open AlgebraicGeometry CategoryTheory

theorem
    _root_.Algebra.IsSmoothAt.of_isSmoothAt_of_smooth (R S T : Type u) [CommRing R] [CommRing S]
        [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.FinitePresentation R S] [Algebra.Smooth S T] (𝔓 : Ideal T) [𝔓.IsPrime]
    (h : Algebra.IsSmoothAt R 𝔓) (𝔭 : Ideal S) [𝔭.IsPrime] (h𝔭 : 𝔓.under S = 𝔭) :
    Algebra.IsSmoothAt R 𝔭 := by
  have : Algebra.FinitePresentation R T := Algebra.FinitePresentation.trans R S T
  let p : PrimeSpectrum S := ⟨𝔭, inferInstance⟩
  let q : PrimeSpectrum T := ⟨𝔓, inferInstance⟩
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let g := Spec.map (CommRingCat.ofHom (algebraMap S T))
  have : Smooth g := by
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap S T)))
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    infer_instance
  have hcomp : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    dsimp only [g, f]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R S T]
  have hpoint : g.base q = p := PrimeSpectrum.ext h𝔭
  have hSource : InfinitesimalLifting.SmoothAt (Spec.map (CommRingCat.ofHom (algebraMap R T))) q :=
    (InfinitesimalLifting.smoothAt_specMap_iff (R := R) q).mpr
      ((Algebra.smoothAt_iff_isSmoothAt R T 𝔓).mpr h)
  have hmem := (InfinitesimalLifting.smoothAt_iff_mem_largestOpen
    (Spec.map (CommRingCat.ofHom (algebraMap R T))) q).mp hSource
  rw [← hcomp, ← preimage_largestOpen_smooth (@Smooth.{u}) g f] at hmem
  change g.base q ∈ largestOpen (@Smooth.{u}) f at hmem
  rw [hpoint] at hmem
  exact (Algebra.smoothAt_iff_isSmoothAt R S 𝔭).mp
    ((InfinitesimalLifting.smoothAt_specMap_iff (R := R) p).mp
      ((InfinitesimalLifting.smoothAt_iff_mem_largestOpen f p).mpr hmem))

end AbelianVarieties.NOSProofs.SmoothDescent
end
