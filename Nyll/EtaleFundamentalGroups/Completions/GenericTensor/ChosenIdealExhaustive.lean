/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Nyll.EtaleFundamentalGroups.Completions.Chosen.DVRProductCoordinate
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Nyll.SchemeTheory.Normalization.Products.LocalRingFactor

/-!
# Exhaustion of completed generic tensor components

For a finite Dedekind extension of a DVR, every maximal component of the
completed generic tensor product is the component canonically selected by a
unique completed local coordinate (existence is all that is needed here).

The proof works on the finite completed model.  It closes the contracted
generic prime over the completed base DVR, uses the product decomposition to
identify its coordinate, and then uses uniqueness of the generic prime below
that coordinate maximal ideal.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups

universe uV uC uK uL

/-- Contracting a proper ideal of the localization by the nonzero base
scalars gives the zero ideal in the base domain. -/
private theorem under_eq_bot_of_localized_nonZeroDivisors
    (R : Type*) (B : Type*) (S : Type*)
    [CommSemiring R] [IsDomain R]
    [instB : CommSemiring B] [instS : CommSemiring S]
    [Algebra R B] [Algebra B S]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) S]
    (J : Ideal S) (hJ : J ≠ ⊤) : (J.under B).under R = ⊥ := by
  apply le_antisymm
  · intro z hz
    by_contra hz0
    have hzM : algebraMap R B z ∈
        Algebra.algebraMapSubmonoid B (nonZeroDivisors R) :=
      ⟨z, mem_nonZeroDivisors_iff_ne_zero.mpr hz0, rfl⟩
    have hzJ : algebraMap B S (algebraMap R B z) ∈ J := hz
    have hu : IsUnit (algebraMap B S (algebraMap R B z)) :=
      IsLocalization.map_units
        (M := Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) S
        ⟨algebraMap R B z, hzM⟩
    exact hJ (J.eq_top_of_isUnit_mem hzJ hu)
  · exact bot_le

/-- A maximal ideal of a product is the coordinate maximal ideal when its
    given coordinate prime contracts to that product ideal. -/
private theorem coordinate_prime_eq_of_maximal_comap
    {ι : Type*} (A : ι → Type*)
    [∀ j, CommRing (A j)] [∀ j, IsLocalRing (A j)]
    (P : Ideal (∀ j, A j)) (hP : P.IsMaximal)
    (i : ι) (q : PrimeSpectrum (A i))
    (hq : q.asIdeal.comap (Pi.evalRingHom A i) = P) :
    P = productCoordinatePrime A i := by
  have hMapped :
      (q.asIdeal.comap (Pi.evalRingHom A i)).map (Pi.evalRingHom A i) =
        q.asIdeal :=
    Ideal.map_comap_of_surjective (Pi.evalRingHom A i)
      (Pi.evalRingHom A i).surjective q.asIdeal
  have hComapMax : (q.asIdeal.comap (Pi.evalRingHom A i)).IsMaximal :=
    hq.symm ▸ hP
  have hOr := Ideal.map_eq_top_or_isMaximal_of_surjective
    (Pi.evalRingHom A i) (Pi.evalRingHom A i).surjective hComapMax
  have hMappedMax :=
    hOr.resolve_left (fun h => q.isPrime.ne_top (hMapped.symm.trans h))
  have hqmax : q.asIdeal.IsMaximal := hMapped ▸ hMappedMax
  have hqeq : q.asIdeal = IsLocalRing.maximalIdeal (A i) :=
    (IsLocalRing.isMaximal_iff (R := A i)).mp hqmax
  exact hq.symm.trans
    (congrArg (fun I : Ideal (A i) => I.comap (Pi.evalRingHom A i)) hqeq)

private theorem exists_map_eq_ker_coordinateEval
    {S : Type*} {ι : Type*} [CommRing S] [Finite ι]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    [∀ i, IsDiscreteValuationRing (A i)]
    (E : S ≃+* ∀ i, A i) (N P : Ideal S) (hN : N.IsPrime) (hP : P.IsMaximal)
    (hNP : N ≤ P) (hNneP : N ≠ P) :
    ∃ Q, N.map E.toRingHom = RingHom.ker (Pi.evalRingHom A Q) := by
  let : N.IsPrime := hN
  let : P.IsMaximal := hP
  let Pprod := P.map E.toRingHom
  let : Pprod.IsMaximal := Ideal.map_isMaximal_of_equiv E (p := P)
  let pSpec : PrimeSpectrum (∀ Q : ι, A Q) :=
    ⟨Pprod, (inferInstance : Pprod.IsMaximal).isPrime⟩
  obtain ⟨Q, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq pSpec
  have hqcomap : q.asIdeal.comap (Pi.evalRingHom A Q) = Pprod :=
    congrArg PrimeSpectrum.asIdeal hq
  have hPprod : Pprod = productCoordinatePrime A Q :=
    coordinate_prime_eq_of_maximal_comap A Pprod
      (inferInstance : Pprod.IsMaximal) Q q hqcomap
  let Nprod := N.map E.toRingHom
  let : Nprod.IsPrime := Ideal.map_isPrime_of_equiv E (I := N)
  have hNprodP : Nprod ≤ productCoordinatePrime A Q := by
    rw [← hPprod]
    exact Ideal.map_mono hNP
  have hNprodNe : Nprod ≠ productCoordinatePrime A Q := by
    intro hEq
    exact hNneP (E.idealComapOrderIso.symm.injective
      (hEq.trans hPprod.symm))
  exact ⟨Q, prime_eq_ker_coordinateEval_of_le_of_ne A Q Nprod hNprodP hNprodNe⟩

private theorem exists_generic_ideal_of_localization
    (R : Type*) {U G₀ G ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing U] [Algebra R U] [Module.Finite R U]
    [CommRing G₀] [Algebra U G₀]
    [IsLocalization (Algebra.algebraMapSubmonoid U (nonZeroDivisors R)) G₀]
    [CommRing G] [Finite ι]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    [∀ i, IsDiscreteValuationRing (A i)]
    (e : G₀ ≃+* G) (E : U ≃+* ∀ i, A i) (I : ι → Ideal G₀)
    (hI : ∀ Q, ((I Q).under U).map E.toRingHom = RingHom.ker (Pi.evalRingHom A Q))
    (m : Ideal G) (hm : m.IsMaximal) :
    ∃ Q, (I Q).map e.toRingHom = m := by
  let m₀ := m.comap e.toRingHom
  have hm₀ : m₀.IsPrime := hm.isPrime.comap _
  let N := m₀.under U
  have hprime : N.IsPrime := hm₀.comap (algebraMap U G₀)
  have hzero : N.under R = ⊥ :=
    under_eq_bot_of_localized_nonZeroDivisors R U G₀ m₀ hm₀.ne_top
  let : Algebra.IsIntegral R U := Algebra.IsIntegral.of_finite R U
  obtain ⟨P, hP, hNP⟩ := Ideal.exists_le_maximal N hprime.ne_top
  have hNneP : N ≠ P := by
    intro h
    have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) P
    exact IsDiscreteValuationRing.not_a_field R <|
      (IsLocalRing.eq_maximalIdeal hmax).symm.trans (h ▸ hzero)
  obtain ⟨Q, hQ⟩ := exists_map_eq_ker_coordinateEval A E N P hprime hP hNP hNneP
  have hN : N = (I Q).under U :=
    E.idealComapOrderIso.symm.injective (hQ.trans (hI Q).symm)
  have h : m₀ = I Q :=
    (IsLocalization.orderEmbedding (Algebra.algebraMapSubmonoid U (nonZeroDivisors R))
      G₀).injective hN
  exact ⟨Q, (congrArg (Ideal.map e.toRingHom) h.symm).trans
    (e.idealComapOrderIso.symm_apply_apply m)⟩

variable {V : Type uV} {C : Type uC}
variable [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable [CommRing C] [IsDedekindDomain C]
variable [Algebra V C] [Algebra.IsIntegral V C]
variable [Module.IsTorsionFree V C] [Module.Finite V C]
variable {K : Type uK} [Field K] [Algebra V K] [IsFractionRing V K]
variable {L : Type uL} [Field L] [Algebra C L] [IsFractionRing C L]
variable [Algebra V L] [IsScalarTower V C L]
variable [Algebra K L] [IsScalarTower V K L]

private theorem exists_completed_ideal_of_product
    {Vhat Khat : Type*} [CommRing Vhat] [IsDomain Vhat] [IsDiscreteValuationRing Vhat]
    [Algebra V Vhat] [IsLocalHom (algebraMap V Vhat)] [Module.FaithfullyFlat V Vhat]
    [Field Khat] [Algebra Vhat Khat] [IsFractionRing Vhat Khat]
    [Algebra V Khat] [Algebra K Khat] [IsScalarTower V K Khat] [IsScalarTower V Vhat Khat]
    (hmax : (IsLocalRing.maximalIdeal V).map (algebraMap V Vhat) =
      IsLocalRing.maximalIdeal Vhat)
    (hres : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap V Vhat)))
    (A : (IsLocalRing.maximalIdeal V).primesOver C → Type*)
    [∀ Q, CommRing (A Q)] [∀ Q, IsDomain (A Q)] [∀ Q, IsDiscreteValuationRing (A Q)]
    (E : (Vhat ⊗[V] C) ≃+* ∀ Q, A Q)
    (hE : ∀ Q : (IsLocalRing.maximalIdeal V).primesOver C,
      (completedBaseChangeChosenGenericPrime
        (R := V) (R' := Vhat) hmax hres Q.val).map E.toRingHom =
      RingHom.ker (Pi.evalRingHom A Q))
    (m : Ideal (Khat ⊗[K] L)) (hm : m.IsMaximal) :
    ∃ Q : (IsLocalRing.maximalIdeal V).primesOver C,
      completedGenericTensorChosenIdeal
        (R := V) (R' := Vhat) (C := C) (K := K) (L := L) (K' := Khat)
        hmax hres Q.val = m := by
  let U := Vhat ⊗[V] C
  let G₀ := Khat ⊗[Vhat] U
  let : Algebra Vhat U := Algebra.TensorProduct.leftAlgebra
  let : Algebra U G₀ := Algebra.TensorProduct.rightAlgebra
  let : IsLocalization (Algebra.algebraMapSubmonoid U (nonZeroDivisors Vhat)) G₀ :=
    IsLocalization.tensorRight (R := Vhat) (S := U) (A := Khat) (nonZeroDivisors Vhat)
  let e := completedGenericFiberEquiv
    (R := V) (R' := Vhat) (C := C) (K := K) (L := L) (K' := Khat)
  let : Module.Finite Vhat U := Module.Finite.base_change V Vhat C
  let I : (IsLocalRing.maximalIdeal V).primesOver C → Ideal G₀ := fun Q =>
    completedBaseChangeChosenGenericIdeal (R := V) (R' := Vhat) (K' := Khat) hmax hres Q.val
  have hI (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
      ((I Q).under U).map E.toRingHom = RingHom.ker (Pi.evalRingHom A Q) := by
    have h := completedBaseChangeChosenGenericIdeal_comap
      (R := V) (R' := Vhat) (K' := Khat) hmax hres Q.val
    exact (congrArg (Ideal.map E.toRingHom) h).trans (hE Q)
  exact exists_generic_ideal_of_localization Vhat (U := U) (G₀ := G₀)
    A e.toRingEquiv E I hI m hm

/-- Every maximal ideal of the completed generic tensor product is the
canonical ideal selected by some prime of `C` above the closed point of
`V`. -/
theorem exists_completedGenericTensorChosenIdeal_eq
    :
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
    let : Algebra K Khat := standardDVFCompletionAlgebra V K
    let : Algebra V Khat :=
      standardDVFCompletionBaseAlgebra (V := V) (K := K)
    let : SMul K Khat := (standardDVFCompletionAlgebra V K).toSMul
    let : Module K Khat :=
      (standardDVFCompletionAlgebra V K).toModule
    let : SMul V Khat :=
      (standardDVFCompletionBaseAlgebra (V := V) (K := K)).toSMul
    let : Module V Khat :=
      (standardDVFCompletionBaseAlgebra (V := V) (K := K)).toModule
    let : IsScalarTower V K Khat :=
      standardDVFCompletion_isScalarTower (V := V) (K := K)
    let : IsScalarTower V Vhat Khat :=
      standardDVRCompletionValuationSubring_isScalarTower
        (V := V) (K := K)
    let G := Khat ⊗[K] L
    ∀ m : Ideal G, m.IsMaximal →
      ∃ Q : (IsLocalRing.maximalIdeal V).primesOver C,
      let hmax := standardDVRToCompletion_maximalIdeal_map_eq V K
      let hres := standardDVRToCompletion_residueFieldMap_bijective V K
      completedGenericTensorChosenIdeal
        (R := V) (R' := Vhat) (C := C) (K := K) (L := L) (K' := Khat)
        hmax hres Q.val = m := by
  intro H Vhat Khat algVVhat hloc hflat algKKhat algVKhat smulK modK smulV modV
    towerK towerVhat G m hm
  exact exists_completed_ideal_of_product
    (V := V) (Vhat := Vhat) (C := C) (K := K) (Khat := Khat) (L := L)
    (standardDVRToCompletion_maximalIdeal_map_eq V K)
    (standardDVRToCompletion_residueFieldMap_bijective V K)
    (fun Q => completedPrimeValuationSubring (L := L) Q)
    (completedDVRIntegralExtensionLocalFactorsRingEquiv
      (V := V) (C := C) (K := K) (L := L))
    (fun Q => (completedBaseChangeChosenPrimes_map_localFactors
      (V := V) (C := C) (K := K) (L := L) Q).2) m hm

end EtaleFundamentalGroups
