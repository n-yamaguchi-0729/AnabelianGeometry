/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.RegularRing.GlobalDimension
public import Nyll.EtaleFundamentalGroups.Completions.DVR.IntegralExtensionEtaleDescent
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.UniformizerNormalizationEtale
public import Nyll.EtaleFundamentalGroups.Kummer.Completions.RootTensor.EtalePrescribedExponent
public import Nyll.EtaleFundamentalGroups.Kummer.GenericTensor.Refinement.NormalizationLocal
public import Nyll.EtaleFundamentalGroups.Kummer.SelectedRoot.Prime.Completion
public import Nyll.EtaleFundamentalGroups.Kummer.SelectedRoot.Prime.NormalizationEtale
public import Nyll.EtaleFundamentalGroups.Kummer.SelectedRoot.Prime.StandardCompletionField
public import Nyll.EtaleFundamentalGroups.Normalization.IntegralClosure.BaseRingEquiv
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.TensorProduct.Basic
public import Nyll.SchemeTheory.LocalGeometry.HeightOne.Localization

/-!
# Etale descent at the selected root prime

For a fixed component of the generic tensor product after adjoining an
`N`-th root of a DVR uniformizer, every completed normalization factor is
identified with a refined component of the completed root tensor product.
The prescribed-exponent component theorem makes those factors etale, and
faithfully flat completion descends etaleness to the selected root DVR.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

attribute [-instance] instAlgebraAtPrimeFractionRing

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe uR uC uL uB uF

/-- A prime element defines the prime ideal used at a selected root. -/
theorem spanSingletonIsPrime
    {R : Type uR} [CommRing R] [IsDomain R]
    {p : R} [hp : Fact (Prime p)] :
    (Ideal.span ({p} : Set R)).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime hp.out

attribute [local instance] spanSingletonIsPrime

/-- The completion maps from both tensor factors agree on the base ring.
This computation is checked before entering the larger descent proof. -/
private theorem selectedRootCompletion_algebraMap
    {R : Type uR} [CommRing R] [IsDomain R] [IsRegularRing R]
    {N : ℕ} (hN : 0 < N) {p : R} (hp : Prime p) :
    let P := Ideal.span ({p} : Set R)
    let D := AdjoinRoot (X ^ N - C p)
    let q := Ideal.span
      ({AdjoinRoot.root (X ^ N - C p)} : Set D)
    let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
    let : q.IsPrime := Ideal.isPrime_span_singleton_of_prime
      (prime_adjoinRoot_root_of_prime hN hp)
    let V := Localization.AtPrime P
    let : IsDiscreteValuationRing V :=
      (localizationAtSpan_dvr_and_prime R p hp).1
    let : IsDomain V := inferInstanceAs (IsDomain (Localization.AtPrime P))
    let K := FractionRing V
    let : IsFractionRing V K := inferInstance
    let Vhat := standardDVFCompletionValuationSubring V K
    let : Algebra V Vhat :=
      standardDVFCompletionValuationSubringAlgebra V K
    let pV := algebraMap R V p
    let pHat := standardDVRCompletionValuationSubringElement V K pV
    let Rhat := AdjoinRoot (X ^ N - C pHat)
    let : q.LiesOver P := span_root_liesOver_span_radicand hN hp
    let : Algebra V (Localization.AtPrime q) :=
      Localization.AtPrime.algebraOfLiesOver P q
    let : Algebra (Localization.AtPrime q) Rhat :=
      adjoinRootLocalizationAtRootPrimeCompletionAlgebra hN hp
    ∀ v : V, algebraMap Vhat Rhat (algebraMap V Vhat v) =
      algebraMap (Localization.AtPrime q) Rhat (algebraMap V (Localization.AtPrime q) v) := by
  intro P D q hP hq V hV hDomainV K hK Vhat aVVhat pV pHat Rhat hqP aVW aWRhat v
  let W := Localization.AtPrime q
  let T := Vhat ⊗[V] W
  let inLeft : Vhat →ₐ[V] T := Algebra.TensorProduct.includeLeft
  let inRight : W →ₐ[V] T := Algebra.TensorProduct.includeRight
  let e : T ≃ₐ[Vhat] Rhat := adjoinRootLocalizationAtRootPrimeCompletionAlgEquiv hN hp
  exact (e.commutes (algebraMap V Vhat v)).symm.trans
    (congrArg e ((inLeft.commutes v).trans (inRight.commutes v).symm))

private theorem completionTower_apply
    {V K A B C D : Type*} [CommRing V] [CommRing K] [CommRing A]
    [CommRing B] [CommRing C] [CommRing D]
    [Algebra V K] [Algebra V A] [Algebra V B] [Algebra K B] [Algebra A B]
    [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower V K B] [IsScalarTower V A B]
    [IsScalarTower A B D] [IsScalarTower A C D] (v : V) :
    algebraMap B D (algebraMap K B (algebraMap V K v)) =
      algebraMap C D (algebraMap A C (algebraMap V A v)) := by
  rw [← IsScalarTower.algebraMap_apply V K B,
    IsScalarTower.algebraMap_apply V A B, ← IsScalarTower.algebraMap_apply A B D,
    IsScalarTower.algebraMap_apply A C D]

/-- The two factorizations through the completed fields agree because they
agree on the base of the fraction field. -/
private theorem completionTower_of_agreement
    {V K A B W E C D : Type*}
    [CommRing V] [Field K] [CommRing A] [CommRing B]
    [CommRing W] [CommRing E] [CommRing C] [Field D]
    [Algebra V K] [IsFractionRing V K]
    [Algebra V A] [Algebra V B] [Algebra K B] [Algebra A B]
    [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower V K B] [IsScalarTower V A B]
    [IsScalarTower A B D] [IsScalarTower A C D]
    [Algebra V W] [Algebra V E] [Algebra K E] [Algebra W E]
    [Algebra W C] [Algebra W D] [Algebra E D]
    [IsScalarTower V K E] [IsScalarTower V W E]
    [IsScalarTower W E D] [IsScalarTower W C D]
    [Algebra K D] [IsScalarTower K B D]
    (h : ∀ v : V, algebraMap A C (algebraMap V A v) =
      algebraMap W C (algebraMap V W v)) :
    IsScalarTower K E D := by
  apply IsScalarTower.of_algebraMap_eq'
  apply IsFractionRing.ringHom_ext (A := V)
  intro v
  rw [IsScalarTower.algebraMap_apply K B D, RingHom.comp_apply]
  exact (completionTower_apply (K := K) (A := A) (B := B) (C := C) (D := D) v).trans
    ((congrArg (algebraMap C D) (h v)).trans
      (completionTower_apply (K := K) (A := W) (B := E) (C := C) (D := D) v).symm)

private theorem etale_refined_component
    {K : Type*} {Kroot : Type*} {Fhat : Type*} {L : Type*} {Rhat : Type*}
    [Field K] [Field Kroot] [Field Fhat] [Field L]
    [CommRing Rhat] [Algebra K Kroot] [Algebra Kroot Fhat] [Algebra K Fhat]
    [IsScalarTower K Kroot Fhat] [Algebra K L] [Algebra Rhat Fhat]
    (m : Ideal (Kroot ⊗[K] L)) [m.IsMaximal]
    (h : ∀ (n : Ideal (Fhat ⊗[K] L)) [n.IsMaximal],
      let : Algebra Rhat (GenericTensorFieldComponent n) :=
        genericTensorFieldComponentLeftScalarAlgebra (R := Rhat) n
      Algebra.Etale Rhat (integralClosure Rhat (GenericTensorFieldComponent n)))
    (qF : Ideal (Fhat ⊗[Kroot] GenericTensorFieldComponent m)) [qF.IsMaximal] :
    let : Algebra Rhat (GenericTensorFieldComponent qF) :=
      genericTensorFieldComponentLeftScalarAlgebra (R := Rhat) qF
    Algebra.Etale Rhat (integralClosure Rhat (GenericTensorFieldComponent qF)) := by
  intro rhatPqFAlgebra
  let n : Ideal (Fhat ⊗[K] L) := genericTensorRefineChosenComponentIdeal
    (K₀ := K) (K₁ := Kroot) (F := Fhat) (L := L) m qF
  let : n.IsMaximal :=
    genericTensorRefineChosenComponentIdeal_isMaximal
      (K₀ := K) (K₁ := Kroot) (F := Fhat) (L := L) m qF
  let Pn := GenericTensorFieldComponent n
  let : Algebra Rhat Pn :=
    genericTensorFieldComponentLeftScalarAlgebra (R := Rhat) n
  have hRoot : Algebra.Etale Rhat (integralClosure Rhat Pn) := h n
  let eNormalization : integralClosure Rhat Pn ≃ₐ[Rhat]
      integralClosure Rhat (GenericTensorFieldComponent qF) :=
    genericTensorRefineChosenComponentIntegralClosureAlgEquiv
      (B := Rhat) (K₀ := K) (K₁ := Kroot) (F := Fhat) (L := L) m qF
  exact Algebra.Etale.of_equiv eNormalization

/-- If every ramification index over the original DVR divides `N`, then the
normalization of the selected-root DVR in every fixed post-root generic
tensor component is etale. -/
theorem integralClosure_selectedRootPrime_genericTensorComponent_etale_of_ramification_dvd
    {R : Type uR} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    {N : ℕ} (hN : 0 < N) {p : R} [hp : Fact (Prime p)]
    {C : Type uC} [CommRing C] [IsDedekindDomain C]
    [Algebra (Localization.AtPrime (Ideal.span ({p} : Set R))) C]
    [Algebra.IsIntegral (Localization.AtPrime (Ideal.span ({p} : Set R))) C]
    [Module.IsTorsionFree (Localization.AtPrime (Ideal.span ({p} : Set R))) C]
    [Module.Finite (Localization.AtPrime (Ideal.span ({p} : Set R))) C]
    {L : Type uL} [Field L] [Algebra C L] [IsFractionRing C L]
    [Algebra (Localization.AtPrime (Ideal.span ({p} : Set R))) L]
    [IsScalarTower (Localization.AtPrime (Ideal.span ({p} : Set R))) C L]
    [Algebra (FractionRing (Localization.AtPrime
      (Ideal.span ({p} : Set R)))) L]
    [IsScalarTower (Localization.AtPrime (Ideal.span ({p} : Set R)))
      (FractionRing (Localization.AtPrime (Ideal.span ({p} : Set R)))) L]
    [FiniteDimensional
      (FractionRing (Localization.AtPrime (Ideal.span ({p} : Set R)))) L]
    [Algebra.IsSeparable
      (FractionRing (Localization.AtPrime (Ideal.span ({p} : Set R)))) L]
    (hdiv : ∀ Q : (IsLocalRing.maximalIdeal
        (Localization.AtPrime (Ideal.span ({p} : Set R)))).primesOver C,
      Q.val.ramificationIdx
        (Localization.AtPrime (Ideal.span ({p} : Set R))) ∣ N)
    (hCharZero : CharZero
      (Localization.AtPrime (Ideal.span ({p} : Set R)) ⧸
        IsLocalRing.maximalIdeal
          (Localization.AtPrime (Ideal.span ({p} : Set R))))) :
    let : IsRegularRing R :=
      ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).mp (inferInstance : IsRegularLocalRing R)
    let P := Ideal.span ({p} : Set R)
    let D := AdjoinRoot (X ^ N - Polynomial.C p)
    let q := Ideal.span
      ({AdjoinRoot.root (X ^ N - Polynomial.C p)} : Set D)
    let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp.out
    let : q.IsPrime := Ideal.isPrime_span_singleton_of_prime
      (prime_adjoinRoot_root_of_prime hN hp.out)
    let : q.LiesOver P := span_root_liesOver_span_radicand hN hp.out
    let V := Localization.AtPrime P
    let : IsDiscreteValuationRing V :=
      (localizationAtSpan_dvr_and_prime R p hp.out).1
    let K := FractionRing V
    let : IsFractionRing V K := inferInstance
    let pV := algebraMap R V p
    let Rn := AdjoinRoot (X ^ N - Polynomial.C pV)
    let W := Localization.AtPrime q
    let : Algebra V W := Localization.AtPrime.algebraOfLiesOver P q
    let : IsDomain W := (adjoinRootLocalizationAtRootPrime_dvr hN hp.out).choose
    let : IsDiscreteValuationRing W :=
      (adjoinRootLocalizationAtRootPrime_dvr hN hp.out).choose_spec
    let eLocal : Rn ≃ₐ[V] W :=
      adjoinRootLocalizationAtRootPrimeAlgEquiv hN hp.out
    let : Module.Free V Rn :=
      @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free _ _ pV _ ⟨hN.ne'⟩
    let : Module.Free V W := Module.Free.of_equiv eLocal.toLinearEquiv
    let Kroot := FractionRing W
    let : FaithfulSMul V W := inferInstance
    let : FaithfulSMul V Kroot := FaithfulSMul.trans V W Kroot
    let : Algebra K Kroot := FractionRing.liftAlgebra V Kroot
    ∀ (m : Ideal (Kroot ⊗[K] L)) (hm : m.IsMaximal),
      let : m.IsMaximal := hm
      let M := GenericTensorFieldComponent m
      let : Algebra W M :=
        genericTensorFieldComponentLeftScalarAlgebra (R := W) m
      Algebra.Etale W (integralClosure W M) := by
  classical
  intro hRegular P D q hP hq hqP V hV K hK pV Rn W aVW hDomainW hDvrW eLocal
    hFreeRn hFreeW Kroot hFaithVW hFaithVKroot aKKroot
  let : IsScalarTower V K Kroot :=
    FractionRing.isScalarTower_liftAlgebra V Kroot
  intro m hm hmInstance M wMAlgebra
  let : SMul W M := wMAlgebra.toSMul
  let : Module W M := wMAlgebra.toModule
  let : IsScalarTower W Kroot M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let H := standardDVFCompletionCompleteDVF V K
  let Vhat := H.valuationSubring
  let Khat := standardDVFCompletionField V K
  let : Algebra V Vhat :=
    standardDVFCompletionValuationSubringAlgebra V K
  let : IsLocalHom (algebraMap V Vhat) :=
    standardDVRToCompletion_isLocalHom V K
  let : Module.FaithfullyFlat V Vhat :=
    standardDVRCompletionValuationSubring_faithfullyFlat
      (V := V) (K := K)
  let kKhatAlgebra : Algebra K Khat := standardDVFCompletionAlgebra V K
  let vKhatAlgebra : Algebra V Khat :=
    standardDVFCompletionBaseAlgebra (V := V) (K := K)
  let : SMul K Khat := kKhatAlgebra.toSMul
  let : Module K Khat := kKhatAlgebra.toModule
  let : SMul V Khat :=
    vKhatAlgebra.toSMul
  let : Module V Khat :=
    vKhatAlgebra.toModule
  let : IsScalarTower V K Khat :=
    standardDVFCompletion_isScalarTower (V := V) (K := K)
  let : SMul Vhat Khat :=
    (Algebra.ofSubsemiring H.valuation.valuationSubring).toSMul
  let : IsScalarTower V Vhat Khat :=
    standardDVRCompletionValuationSubring_isScalarTower
      (V := V) (K := K)
  have hpiV : IsLocalRing.maximalIdeal V =
      Ideal.span ({pV} : Set V) :=
    localizationAtPrime_maximalIdeal_eq_span_of_eq_span P p rfl
  let pHat := standardDVRCompletionValuationSubringElement V K pV
  have hpHat : H.valuation.IsUniformizer (pHat : Khat) :=
    standardDVRCompletionValuationSubringElement_isUniformizer
      V K pV hpiV
  let Rhat := AdjoinRoot (X ^ N - Polynomial.C pHat)
  let : IsDomain Rhat :=
    completeDVFRootRing_isDomain H pHat hpHat N hN
  let Fhat := FractionRing Rhat
  let khatFhatAlgebra : Algebra Khat Fhat :=
    completeDVFRootFractionFieldAlgebra H pHat hpHat N hN
  let : SMul Khat Fhat := khatFhatAlgebra.toSMul
  let : IsScalarTower Vhat Khat Fhat :=
    completeDVFRootFractionField_isScalarTower H pHat hpHat N hN
  let kFhatAlgebra : Algebra K Fhat :=
    ((algebraMap Khat Fhat).comp (algebraMap K Khat)).toAlgebra
  let : SMul K Fhat := kFhatAlgebra.toSMul
  let : IsScalarTower K Khat Fhat :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := Khat) (A := Fhat)
      (fun _x : K => rfl)
  let : FiniteDimensional Khat Fhat :=
    pureRadicalFractionField_finiteDimensional hN pHat
  let : Algebra W Rhat :=
    adjoinRootLocalizationAtRootPrimeCompletionAlgebra hN hp.out
  let : Module.FaithfullyFlat W Rhat :=
    adjoinRootLocalizationAtRootPrimeCompletion_faithfullyFlat hN hp.out
  let : FaithfulSMul W Rhat :=
    Module.FaithfullyFlat.faithfulSMul
  let : FaithfulSMul W Fhat := FaithfulSMul.trans W Rhat Fhat
  let krootFhatAlgebra : Algebra Kroot Fhat := FractionRing.liftAlgebra W Fhat
  let : SMul Kroot Fhat := krootFhatAlgebra.toSMul
  let : IsScalarTower W Kroot Fhat :=
    FractionRing.isScalarTower_liftAlgebra W Fhat
  let : IsScalarTower K Kroot Fhat :=
    completionTower_of_agreement (V := V) (K := K) (A := Vhat) (B := Khat)
      (W := W) (E := Kroot) (C := Rhat) (D := Fhat)
      (selectedRootCompletion_algebraMap (R := R) hN hp.out)
  apply integralClosure_etale_of_standardCompletion_equiv_components W Kroot M Rhat Fhat
    (adjoinRootLocalizationAtRootPrimeStandardCompletionAlgEquiv hN hp.out)
  apply etale_refined_component (K := K) (Kroot := Kroot) (Fhat := Fhat)
    (Rhat := Rhat) (L := L) m
  intro n hn
  exact integralClosure_completedRootTensorComponent_etale_of_ramification_dvd
    (V := V) (C := C) (K := K) (L := L) pV hpiV N hN hdiv hCharZero n hn

end EtaleFundamentalGroups.Kummer

end
