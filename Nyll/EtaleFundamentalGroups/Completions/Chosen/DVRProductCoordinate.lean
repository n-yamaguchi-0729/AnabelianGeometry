/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Completions.Chosen.GenericComponent
public import Nyll.EtaleFundamentalGroups.Completions.DVR.IntegralExtensionLocalFactors
public import Nyll.SchemeTheory.RingTheory.GenericFiber.DVRProductComponent
import Nyll.SchemeTheory.RingTheory.AdicCompletion.FaithfullyFlat
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The completed component selected by a normalization prime

For a finite Dedekind extension of a DVR, the completed tensor product is the
product of the completed local DVRs.  This file proves that the closed prime
and the generic prime selected from a fixed prime `Q` become, respectively,
the maximal ideal and the zero prime in the `Q`-coordinate.  Consequently the
generic tensor component selected from `Q` is the fraction field of that same
completed local DVR.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups

universe uV uC uK uL

variable {V : Type uV} {C : Type uC}
variable [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable [CommRing C] [IsDedekindDomain C]
variable [Algebra V C] [Algebra.IsIntegral V C]
variable [Module.IsTorsionFree V C] [Module.Finite V C]
variable {K : Type uK} [Field K] [Algebra V K] [IsFractionRing V K]
variable {L : Type uL} [Field L] [Algebra C L] [IsFractionRing C L]

/-- The canonical map from a DVR to the valuation subring in its valued-field
completion is faithfully flat. -/
theorem standardDVRCompletionValuationSubring_faithfullyFlat :
    let H := standardDVFCompletionCompleteDVF V K
    let : Algebra V H.valuationSubring :=
      standardDVFCompletionValuationSubringAlgebra V K
    Module.FaithfullyFlat V H.valuationSubring := by
  intro H algebraVH
  have : Module.FaithfullyFlat V (AdicCompletion (IsLocalRing.maximalIdeal V) V) :=
    IsLocalRing.faithfullyFlat_adicCompletion_maximalIdeal V
  exact Module.FaithfullyFlat.of_linearEquiv (R := V)
    (M := AdicCompletion (IsLocalRing.maximalIdeal V) V)
    (standardDVRAdicCompletionEquivCompletionValuationSubring V K).symm.toLinearEquiv

/-- The `V`-algebra structure on the completed fraction field obtained by
composing the fraction-field embedding with the canonical completion map. -/
@[reducible]
noncomputable def standardDVFCompletionBaseAlgebra :
    Algebra V (standardDVFCompletionField V K) :=
  ((standardDVFCompletionMap V K).comp (algebraMap V K)).toAlgebra

/-- The two canonical maps from the original DVR to the completed field,
through its fraction field and through the completed valuation subring, agree.
-/
theorem standardDVRCompletionValuationSubring_isScalarTower :
    let H := standardDVFCompletionCompleteDVF V K
    let Vhat := H.valuationSubring
    let Khat := standardDVFCompletionField V K
    let : Algebra V Vhat :=
      standardDVFCompletionValuationSubringAlgebra V K
    let : Algebra K Khat := standardDVFCompletionAlgebra V K
    let : Algebra V Khat :=
      standardDVFCompletionBaseAlgebra (V := V) (K := K)
    let : SMul V Khat :=
      (standardDVFCompletionBaseAlgebra (V := V) (K := K)).toSMul
    IsScalarTower V Vhat Khat := by
  intro H Vhat Khat algebraVVhat algebraKKhat algebraVKhat smulVKhat
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact coe_standardDVRToCompletionValuationSubringMap V K x

/-- The canonical fraction-field map followed by the completion map is the
canonical `V`-algebra structure on the completed field. -/
theorem standardDVFCompletion_isScalarTower :
    let Khat := standardDVFCompletionField V K
    let : Algebra K Khat := standardDVFCompletionAlgebra V K
    let : Algebra V Khat :=
      standardDVFCompletionBaseAlgebra (V := V) (K := K)
    let : SMul K Khat :=
      (standardDVFCompletionAlgebra V K).toSMul
    let : SMul V Khat :=
      (standardDVFCompletionBaseAlgebra (V := V) (K := K)).toSMul
    IsScalarTower V K Khat := by
  intro Khat algebraKKhat algebraVKhat smulKKhat smulVKhat
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rfl

/-- The algebra structure on a completed local factor induced by its
coordinate in the completed product decomposition. -/
@[reducible]
noncomputable def completedPrimeValuationSubringCompletionAlgebra
    (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
    let H := standardDVFCompletionCompleteDVF V K
    let Vhat := H.valuationSubring
    let : Algebra V Vhat :=
      standardDVFCompletionValuationSubringAlgebra V K
    Algebra Vhat (completedPrimeValuationSubring (L := L) Q) := by
  intro H Vhat algebraVVhat
  let p := IsLocalRing.maximalIdeal V
  let U := Vhat ⊗[V] C
  let A := fun Q' : p.primesOver C =>
    completedPrimeValuationSubring (L := L) Q'
  letI : Algebra Vhat U := Algebra.TensorProduct.leftAlgebra
  let E := completedDVRIntegralExtensionLocalFactorsRingEquiv
    (V := V) (C := C) (K := K) (L := L)
  exact ((Pi.evalRingHom A Q).comp
    (E.toRingHom.comp (algebraMap Vhat U))).toAlgebra

/-- The completed local-factor decomposition as an algebra equivalence over
the completed base DVR. -/
noncomputable def completedDVRIntegralExtensionLocalFactorsCompletionAlgEquiv :
    let p := IsLocalRing.maximalIdeal V
    let H := standardDVFCompletionCompleteDVF V K
    let Vhat := H.valuationSubring
    let : Algebra V Vhat :=
      standardDVFCompletionValuationSubringAlgebra V K
    let U := Vhat ⊗[V] C
    let A := fun Q' : p.primesOver C =>
      completedPrimeValuationSubring (L := L) Q'
    let : Algebra Vhat U := Algebra.TensorProduct.leftAlgebra
    let : ∀ Q', Algebra Vhat (A Q') := fun Q' =>
      completedPrimeValuationSubringCompletionAlgebra
        (V := V) (C := C) (K := K) (L := L) Q'
    U ≃ₐ[Vhat] ∀ Q', A Q' := by
  intro p H Vhat algebraVVhat U A algebraVhatU algebraVhatA
  let E := completedDVRIntegralExtensionLocalFactorsRingEquiv
    (V := V) (C := C) (K := K) (L := L)
  exact AlgEquiv.ofCommutes (R := Vhat) E fun _ => rfl

omit [Algebra.IsIntegral V C] in
/-- A completed local factor is finite over the completed base DVR for the
canonical coordinate algebra structure. -/
theorem completedPrimeValuationSubringCompletionAlgebra_finite
    (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
    let H := standardDVFCompletionCompleteDVF V K
    let Vhat := H.valuationSubring
    let A := completedPrimeValuationSubring (L := L) Q
    let : Algebra V Vhat :=
      standardDVFCompletionValuationSubringAlgebra V K
    let : Algebra Vhat A :=
      completedPrimeValuationSubringCompletionAlgebra
        (V := V) (C := C) (K := K) (L := L) Q
    Module.Finite Vhat A := by
  intro H Vhat A₀ hVVhat
  let p := IsLocalRing.maximalIdeal V
  let A := fun Q' : p.primesOver C =>
    completedPrimeValuationSubring (L := L) Q'
  let U := Vhat ⊗[V] C
  let : Algebra Vhat U := Algebra.TensorProduct.leftAlgebra
  let : ∀ Q', Algebra Vhat (A Q') := fun Q' =>
    completedPrimeValuationSubringCompletionAlgebra
      (V := V) (C := C) (K := K) (L := L) Q'
  let : Module.Finite Vhat U := Module.Finite.base_change V Vhat C
  let E := completedDVRIntegralExtensionLocalFactorsCompletionAlgEquiv
    (V := V) (C := C) (K := K) (L := L)
  let f : U →ₐ[Vhat] A Q := (Pi.evalAlgHom Vhat A Q).comp E.toAlgHom
  exact Module.Finite.of_surjective f.toLinearMap
    ((Pi.evalRingHom A Q).surjective.comp E.surjective)

section GenericFiberTransport

universe uR uF uU uU'

variable {R₀ : Type uR} {F : Type uF} {U₀ : Type uU} {U₁ : Type uU'}
variable [CommRing R₀] [Field F] [Algebra R₀ F]
variable [CommRing U₀] [CommRing U₁] [Algebra R₀ U₀] [Algebra R₀ U₁]

/-- Transporting a generic-fibre ideal through an algebra equivalence
transports its contraction through the same equivalence. -/
theorem genericFiberComponentBaseIdeal_map_tensorProductCongr
    (e : U₀ ≃ₐ[R₀] U₁) (m : Ideal (F ⊗[R₀] U₀)) :
    let eG := Algebra.TensorProduct.congr
      (AlgEquiv.refl : F ≃ₐ[R₀] F) e
    genericFiberComponentBaseIdeal (m.map eG.toRingEquiv.toRingHom) =
      (genericFiberComponentBaseIdeal m).map e.toRingEquiv.toRingHom := by
  intro eG
  unfold genericFiberComponentBaseIdeal
  change Ideal.comap
      (Algebra.TensorProduct.includeRight : U₁ →ₐ[R₀] F ⊗[R₀] U₁)
      (Ideal.map eG.toRingEquiv.toRingHom m) =
    Ideal.map e.toRingEquiv.toRingHom
      (Ideal.comap
        (Algebra.TensorProduct.includeRight : U₀ →ₐ[R₀] F ⊗[R₀] U₀) m)
  have hm : Ideal.map eG.toRingEquiv.toRingHom m =
      Ideal.comap eG.symm.toRingEquiv.toRingHom m :=
    Ideal.map_comap_of_equiv eG.toRingEquiv
  have hn : Ideal.map e.toRingEquiv.toRingHom
        (Ideal.comap
          (Algebra.TensorProduct.includeRight : U₀ →ₐ[R₀] F ⊗[R₀] U₀) m) =
      Ideal.comap e.symm.toRingEquiv.toRingHom
        (Ideal.comap
          (Algebra.TensorProduct.includeRight : U₀ →ₐ[R₀] F ⊗[R₀] U₀) m) :=
    Ideal.map_comap_of_equiv e.toRingEquiv
  rw [hm, hn]
  ext y
  change eG.symm (Algebra.TensorProduct.includeRight y) ∈ m ↔
    Algebra.TensorProduct.includeRight (e.symm y) ∈ m
  rw [← Algebra.TensorProduct.congr_symm]
  simp only [Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    map_one]
  rfl

universe uι uA

/-- Transport a generic-fibre quotient through a product decomposition and
identify it with the fraction field of the coordinate selected by its kernel. -/
noncomputable def genericFiberComponentFractionRingAlgEquivOfCoordinate
    {ι : Type uι} (A : ι → Type uA)
    [∀ j, CommRing (A j)] [∀ j, IsDomain (A j)]
    [∀ j, IsDiscreteValuationRing (A j)] [∀ j, Algebra R₀ (A j)]
    [IsFractionRing R₀ F]
    (i : ι) (e : U₀ ≃ₐ[R₀] ∀ j, A j)
    (m : Ideal (F ⊗[R₀] U₀)) [m.IsMaximal]
    (hker : (genericFiberComponentBaseIdeal m).map e.toRingEquiv.toRingHom =
      RingHom.ker (Pi.evalRingHom A i)) :
    ((F ⊗[R₀] U₀) ⧸ m) ≃ₐ[R₀] FractionRing (A i) := by
  let eG := Algebra.TensorProduct.congr
    (AlgEquiv.refl : F ≃ₐ[R₀] F) e
  let mP := m.map eG.toRingEquiv.toRingHom
  let : mP.IsMaximal :=
    (inferInstance : m.IsMaximal).map_bijective
      (f := eG.toRingEquiv.toRingHom) eG.toRingEquiv.bijective
  have hcontract : genericFiberComponentBaseIdeal mP =
      RingHom.ker (Pi.evalRingHom A i) :=
    (genericFiberComponentBaseIdeal_map_tensorProductCongr e m).trans hker
  have hbelow : genericFiberComponentBaseIdeal mP ≤ productCoordinatePrime A i := by
    rw [hcontract]
    change (⊥ : Ideal (A i)).comap (Pi.evalRingHom A i) ≤
      (IsLocalRing.maximalIdeal (A i)).comap (Pi.evalRingHom A i)
    exact Ideal.comap_mono bot_le
  have hstrict : genericFiberComponentBaseIdeal mP ≠ productCoordinatePrime A i := by
    rw [hcontract]
    intro hEq
    have hbotmax : (⊥ : Ideal (A i)) = IsLocalRing.maximalIdeal (A i) :=
      (Ideal.comap_injective_of_surjective (Pi.evalRingHom A i)
        (Pi.evalRingHom A i).surjective) hEq
    exact IsDiscreteValuationRing.not_a_field (A i) hbotmax.symm
  let q : ((F ⊗[R₀] U₀) ⧸ m) ≃ₐ[R₀]
      ((F ⊗[R₀] (∀ j, A j)) ⧸ mP) :=
    Ideal.quotientEquivAlg m mP eG rfl
  exact q.trans
    (genericFiberDVRProductComponentFractionRingAlgEquiv A i mP hbelow hstrict)

end GenericFiberTransport

/-- Under the product decomposition of the completed finite model, the
closed and generic primes selected from `Q` become the `Q`-coordinate maximal
ideal and the kernel of `Q`-coordinate evaluation. -/
theorem completedBaseChangeChosenPrimes_map_localFactors
    (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
    let H := standardDVFCompletionCompleteDVF V K
    let Vhat := H.valuationSubring
    let : Algebra V Vhat :=
      standardDVFCompletionValuationSubringAlgebra V K
    let : IsLocalHom (algebraMap V Vhat) :=
      standardDVRToCompletion_isLocalHom V K
    let : Module.FaithfullyFlat V Vhat :=
      standardDVRCompletionValuationSubring_faithfullyFlat
        (V := V) (K := K)
    let hmax := standardDVRToCompletion_maximalIdeal_map_eq V K
    let hres := standardDVRToCompletion_residueFieldMap_bijective V K
    let E := completedDVRIntegralExtensionLocalFactorsRingEquiv
      (V := V) (C := C) (K := K) (L := L)
    let A := fun Q' : (IsLocalRing.maximalIdeal V).primesOver C =>
      completedPrimeValuationSubring (L := L) Q'
    let P := completedBaseChangeChosenPrime
      (R := V) (R' := Vhat) Q.val
    let N := completedBaseChangeChosenGenericPrime
      (R := V) (R' := Vhat) hmax hres Q.val
    P.map E.toRingHom = productCoordinatePrime A Q ∧
      N.map E.toRingHom = RingHom.ker (Pi.evalRingHom A Q) := by
  classical
  intro H Vhat algebraVVhat localHomVVhat faithfullyFlatVVhat hmax hres E A P N
  let U := Vhat ⊗[V] C
  let : Algebra C U := Algebra.TensorProduct.rightAlgebra
  have hcomponent :
      (Pi.evalRingHom A Q).comp (E.toRingHom.comp (algebraMap C U)) =
        completedPrimeMap (L := L) Q := by
    ext x
    exact completedDVRIntegralExtensionLocalFactorsRingEquiv_includeRight_apply
      (V := V) (C := C) (K := K) (L := L) x Q
  have hgeom := completedBaseChangeChosenPrime_isMaximal_liesOver
    (R := V) (R' := Vhat) hmax hres Q.val
  have hP_le : P ≤ (productCoordinatePrime A Q).comap E.toRingHom := by
    change Q.val.map (algebraMap C U) ≤
      (productCoordinatePrime A Q).comap E.toRingHom
    rw [Ideal.map_le_iff_le_comap]
    change Q.val ≤ (IsLocalRing.maximalIdeal (A Q)).comap
      ((Pi.evalRingHom A Q).comp (E.toRingHom.comp (algebraMap C U)))
    rw [hcomponent, completedPrimeMap_comap_maximalIdeal]
  have hPcomap :
      P = (productCoordinatePrime A Q).comap E.toRingHom :=
    hgeom.1.eq_of_le
      (Ideal.comap_ne_top E.toRingHom
        (inferInstance : (productCoordinatePrime A Q).IsPrime).ne_top)
      hP_le
  have hPmap : P.map E.toRingHom = productCoordinatePrime A Q := by
    rw [hPcomap, Ideal.map_comap_of_surjective _ E.surjective]
  have hNspec := completedBaseChangeChosenGenericPrime_spec
    (R := V) (R' := Vhat) hmax hres Q.val
  let : N.IsPrime := hNspec.2.1
  let : N.LiesOver (⊥ : Ideal Vhat) := hNspec.2.2
  let : P.LiesOver (IsLocalRing.maximalIdeal Vhat) := hgeom.2
  let : (N.map E.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv E (I := N)
  have hNP : N.map E.toRingHom ≤ productCoordinatePrime A Q := by
    rw [← hPmap]
    exact Ideal.map_mono hNspec.1
  have hNneP : N ≠ P := by
    intro hNP'
    apply IsDiscreteValuationRing.not_a_field Vhat
    rw [P.over_def (IsLocalRing.maximalIdeal Vhat), N.over_def (⊥ : Ideal Vhat), hNP']
  have hNne : N.map E.toRingHom ≠ productCoordinatePrime A Q := by
    intro hmap
    apply hNneP
    apply (Ideal.relIsoOfBijective E.toRingHom E.bijective).symm.injective
    exact hmap.trans hPmap.symm
  exact ⟨hPmap,
    prime_eq_ker_coordinateEval_of_le_of_ne A Q
      (N.map E.toRingHom) hNP hNne⟩

section ChosenTensorComponent

variable [Algebra V L] [IsScalarTower V C L]
variable [Algebra K L] [IsScalarTower V K L]

/-- The generic tensor component selected by `Q` is the fraction field of
the completed local DVR at that same `Q`.  The equivalence is over the
completed base valuation subring. -/
noncomputable def completedGenericTensorChosenComponentFractionRingAlgEquiv
    (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
    let H := standardDVFCompletionCompleteDVF V K
    let Vhat := H.valuationSubring
    let Khat := standardDVFCompletionField V K
    let A := fun Q' : (IsLocalRing.maximalIdeal V).primesOver C =>
      completedPrimeValuationSubring (L := L) Q'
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
    let : SMul K Khat :=
      (standardDVFCompletionAlgebra V K).toSMul
    let : SMul V Khat :=
      (standardDVFCompletionBaseAlgebra (V := V) (K := K)).toSMul
    let : IsScalarTower V K Khat :=
      standardDVFCompletion_isScalarTower (V := V) (K := K)
    let : IsScalarTower V Vhat Khat :=
      standardDVRCompletionValuationSubring_isScalarTower
        (V := V) (K := K)
    let : ∀ Q', Algebra Vhat (A Q') := fun Q' =>
      completedPrimeValuationSubringCompletionAlgebra
        (V := V) (C := C) (K := K) (L := L) Q'
    let hmax := standardDVRToCompletion_maximalIdeal_map_eq V K
    let hres := standardDVRToCompletion_residueFieldMap_bijective V K
    let m := completedGenericTensorChosenIdeal
      (R := V) (R' := Vhat) (C := C) (K := K) (L := L) (K' := Khat)
      hmax hres Q.val
    GenericTensorFieldComponent m ≃ₐ[Vhat] FractionRing (A Q) := by
  classical
  intro H Vhat Khat A algebraVVhat localHomVVhat faithfullyFlatVVhat algebraKKhat
    algebraVKhat smulKKhat smulVKhat towerVKKhat towerVVhatKhat algebraVhatA hmax hres m
  let U := Vhat ⊗[V] C
  let : Algebra Vhat U := Algebra.TensorProduct.leftAlgebra
  let E := completedDVRIntegralExtensionLocalFactorsCompletionAlgEquiv
    (V := V) (C := C) (K := K) (L := L)
  let N := completedBaseChangeChosenGenericPrime
    (R := V) (R' := Vhat) hmax hres Q.val
  let m₀ := completedBaseChangeChosenGenericIdeal
    (R := V) (R' := Vhat) (K' := Khat) hmax hres Q.val
  letI : m₀.IsMaximal := completedBaseChangeChosenGenericIdeal_isMaximal
    (R := V) (R' := Vhat) (K' := Khat) hmax hres Q.val
  have hcontract₀ : genericFiberComponentBaseIdeal m₀ = N :=
    completedBaseChangeChosenGenericIdeal_comap
      (R := V) (R' := Vhat) (K' := Khat) hmax hres Q.val
  have hprimeSpec := completedBaseChangeChosenPrimes_map_localFactors
    (V := V) (C := C) (K := K) (L := L) Q
  dsimp only at hprimeSpec
  let qProduct : ((Khat ⊗[Vhat] U) ⧸ m₀) ≃ₐ[Vhat] FractionRing (A Q) :=
    genericFiberComponentFractionRingAlgEquivOfCoordinate A Q E m₀ (by
      rw [hcontract₀]
      exact hprimeSpec.2)
  let eOriginal := completedGenericFiberEquiv
    (R := V) (R' := Vhat) (C := C) (K := K) (L := L) (K' := Khat)
  have hmOriginal :
      m = m₀.map eOriginal.toRingEquiv.toRingHom := by
    dsimp only [m, m₀, eOriginal, completedGenericTensorChosenIdeal]
  let qOriginalKhat :
      ((Khat ⊗[Vhat] U) ⧸ m₀) ≃ₐ[Khat]
        GenericTensorFieldComponent m :=
    Ideal.quotientEquivAlg m₀ m eOriginal hmOriginal
  let qOriginal :
      ((Khat ⊗[Vhat] U) ⧸ m₀) ≃ₐ[Vhat]
        GenericTensorFieldComponent m :=
    qOriginalKhat.restrictScalars Vhat
  exact qOriginal.symm.trans qProduct

/-- The normalization of the completed base DVR in the generic tensor
component selected by `Q` is the completed local DVR at `Q`. -/
noncomputable def completedGenericTensorChosenIntegralClosureAlgEquiv
    (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
    let H := standardDVFCompletionCompleteDVF V K
    let Vhat := H.valuationSubring
    let Khat := standardDVFCompletionField V K
    let A := fun Q' : (IsLocalRing.maximalIdeal V).primesOver C =>
      completedPrimeValuationSubring (L := L) Q'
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
    let : SMul K Khat :=
      (standardDVFCompletionAlgebra V K).toSMul
    let : SMul V Khat :=
      (standardDVFCompletionBaseAlgebra (V := V) (K := K)).toSMul
    let : IsScalarTower V K Khat :=
      standardDVFCompletion_isScalarTower (V := V) (K := K)
    let : IsScalarTower V Vhat Khat :=
      standardDVRCompletionValuationSubring_isScalarTower
        (V := V) (K := K)
    let : ∀ Q', Algebra Vhat (A Q') := fun Q' =>
      completedPrimeValuationSubringCompletionAlgebra
        (V := V) (C := C) (K := K) (L := L) Q'
    let hmax := standardDVRToCompletion_maximalIdeal_map_eq V K
    let hres := standardDVRToCompletion_residueFieldMap_bijective V K
    let m := completedGenericTensorChosenIdeal
      (R := V) (R' := Vhat) (C := C) (K := K) (L := L) (K' := Khat)
      hmax hres Q.val
    integralClosure Vhat (GenericTensorFieldComponent m) ≃ₐ[Vhat] A Q := by
  classical
  intro H Vhat Khat A algebraVVhat localHomVVhat faithfullyFlatVVhat algebraKKhat
    algebraVKhat smulKKhat smulVKhat towerVKKhat towerVVhatKhat algebraVhatA hmax hres m
  have : Module.Finite Vhat (A Q) :=
    completedPrimeValuationSubringCompletionAlgebra_finite
      (V := V) (C := C) (K := K) (L := L) Q
  have : Algebra.IsIntegral Vhat (A Q) := Algebra.IsIntegral.of_finite Vhat (A Q)
  letI : m.IsMaximal := completedGenericTensorChosenIdeal_isMaximal
    (R := V) (R' := Vhat) (C := C) (K := K) (L := L) (K' := Khat)
    hmax hres Q.val
  let e : GenericTensorFieldComponent m ≃ₐ[Vhat] FractionRing (A Q) :=
    completedGenericTensorChosenComponentFractionRingAlgEquiv
      (V := V) (C := C) (K := K) (L := L) Q
  exact e.mapIntegralClosure.trans
    (IsIntegralClosure.equiv Vhat (integralClosure Vhat (FractionRing (A Q)))
      (FractionRing (A Q)) (A Q))

end ChosenTensorComponent

end EtaleFundamentalGroups

end
