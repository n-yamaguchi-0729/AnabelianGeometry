/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.TensorProduct.Maps
public import StacksFrontier.RingTheory.AdicCompletion.FiniteBaseChange
public import Nyll.SchemeTheory.RingTheory.Localization.Fraction.FieldLocalization
public import Nyll.EtaleFundamentalGroups.Completions.StandardDVF.CompletionAdic

/-!
# Completed local factors of a finite DVR extension

For a finite Dedekind extension `C / V`, base change to the actual valued-field
completion of the fraction field of `V` is the product of the completed local
rings at the primes of `C` above the closed point.  Each local completion is
then identified with the valuation subring in the actual valued-field
completion of the fraction field of `C` for that prime.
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

/-- The valuation subring in the actual completion of the fraction field of
`C`, for the valuation defined by a prime `Q` above the closed point of `V`. -/
noncomputable abbrev completedPrimeValuationSubring
    (Q : (IsLocalRing.maximalIdeal V).primesOver C) : Type uL :=
  let W := Localization.AtPrime Q.val
  let hQ : Q.val ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field V) Q.val
  letI : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hQ W
  letI : Algebra W L :=
    localizationAtPrimeToFractionFieldAlgebra (K := L) Q.val
  letI : IsFractionRing W L :=
    localizationAtPrimeToFractionField_isFractionRing (K := L) Q.val
  (standardDVFCompletionCompleteDVF W L).valuationSubring

/-- The completion of the local ring at `Q` is the valuation subring in its
actual valued-field completion. -/
noncomputable def completedPrimeAdicEquivValuationSubring
    (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
    AdicCompletion
        (IsLocalRing.maximalIdeal (Localization.AtPrime Q.val))
        (Localization.AtPrime Q.val) ≃+*
      completedPrimeValuationSubring (L := L) Q := by
  let W := Localization.AtPrime Q.val
  have hQ : Q.val ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field V) Q.val
  letI : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hQ W
  letI : Algebra W L :=
    localizationAtPrimeToFractionFieldAlgebra (K := L) Q.val
  letI : IsFractionRing W L :=
    localizationAtPrimeToFractionField_isFractionRing (K := L) Q.val
  letI : Algebra W (standardDVFCompletionValuationSubring W L) :=
    standardDVFCompletionValuationSubringAlgebra W L
  exact
    (standardDVRAdicCompletionEquivCompletionValuationSubring W L).toRingEquiv

/-- The canonical map from the integral extension to the completed valuation
subring selected by `Q`. -/
noncomputable def completedPrimeMap
    (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
    C →+* completedPrimeValuationSubring (L := L) Q := by
  let W := Localization.AtPrime Q.val
  have hQ : Q.val ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field V) Q.val
  letI : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hQ W
  letI : Algebra W L :=
    localizationAtPrimeToFractionFieldAlgebra (K := L) Q.val
  letI : IsFractionRing W L :=
    localizationAtPrimeToFractionField_isFractionRing (K := L) Q.val
  exact (standardDVRToCompletionValuationSubringMap W L).comp
    (algebraMap C W)

omit [Algebra.IsIntegral V C] in
/-- The completed factor map remembers the original prime: the completed
maximal ideal contracts exactly to `Q`. -/
theorem completedPrimeMap_comap_maximalIdeal
    (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
    (IsLocalRing.maximalIdeal
      (completedPrimeValuationSubring (L := L) Q)).comap
        (completedPrimeMap (L := L) Q) = Q.val := by
  let W := Localization.AtPrime Q.val
  have hQ : Q.val ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field V) Q.val
  let : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hQ W
  let : Algebra W L :=
    localizationAtPrimeToFractionFieldAlgebra (K := L) Q.val
  let : IsFractionRing W L :=
    localizationAtPrimeToFractionField_isFractionRing (K := L) Q.val
  let F := standardDVFCompletionValuationSubring W L
  let : Algebra W F :=
    standardDVFCompletionValuationSubringAlgebra W L
  let : IsLocalHom (algebraMap W F) :=
    standardDVRToCompletion_isLocalHom W L
  change (IsLocalRing.maximalIdeal F).comap
      ((algebraMap W F).comp (algebraMap C W)) = Q.val
  rw [← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap]
  exact IsLocalization.AtPrime.under_maximalIdeal W Q.val

/-- Stacks 07N9 at the closed point of a DVR, using the DVR itself
as its localization. The algebra structure records the integral factor. -/
noncomputable def completedDVRBaseChangeAlgEquiv :
    (C ⊗[V] AdicCompletion (IsLocalRing.maximalIdeal V) V) ≃ₐ[C]
      ∀ Q : (IsLocalRing.maximalIdeal V).primesOver C,
        AdicCompletion
          (IsLocalRing.maximalIdeal (Localization.AtPrime Q.val))
          (Localization.AtPrime Q.val) := by
  have : IsLocalization.AtPrime V (IsLocalRing.maximalIdeal V) :=
    IsLocalRing.isLocalization_atPrime_maximalIdeal V
  exact (AdicCompletion.nonempty_algEquiv_pi_primesOver (S := C)
    (IsLocalRing.maximalIdeal V) V (fun Q ↦ Localization.AtPrime Q.val)).some

/-- Base change of a finite Dedekind extension to the actual completion of
the base DVR splits into its completed local factors. -/
noncomputable def completedDVRIntegralExtensionLocalFactorsRingEquiv :
    let p := IsLocalRing.maximalIdeal V
    let baseHat := standardDVFCompletionCompleteDVF V K
    letI : Algebra V baseHat.valuationSubring :=
      standardDVFCompletionValuationSubringAlgebra V K
    (baseHat.valuationSubring ⊗[V] C) ≃+*
      ∀ Q : p.primesOver C,
        completedPrimeValuationSubring (L := L) Q := by
  intro p
  let baseHat := standardDVFCompletionCompleteDVF V K
  letI : Algebra V baseHat.valuationSubring :=
    standardDVFCompletionValuationSubringAlgebra V K
  let eBase : AdicCompletion p V ≃ₐ[V] baseHat.valuationSubring :=
    standardDVRAdicCompletionEquivCompletionValuationSubring V K
  let eTensor : (baseHat.valuationSubring ⊗[V] C) ≃ₐ[V]
      (AdicCompletion p V ⊗[V] C) :=
    Algebra.TensorProduct.congr eBase.symm (AlgEquiv.refl : C ≃ₐ[V] C)
  let eSwap := Algebra.TensorProduct.comm V (AdicCompletion p V) C
  let eLocal := completedDVRBaseChangeAlgEquiv (V := V) (C := C)
  let eActual :
      (∀ Q : p.primesOver C,
        AdicCompletion
          (IsLocalRing.maximalIdeal (Localization.AtPrime Q.val))
          (Localization.AtPrime Q.val)) ≃+*
      (∀ Q : p.primesOver C,
        completedPrimeValuationSubring (L := L) Q) :=
    RingEquiv.piCongrRight fun Q =>
      completedPrimeAdicEquivValuationSubring (L := L) Q
  exact eTensor.toRingEquiv.trans
    (eSwap.toRingEquiv.trans (eLocal.toRingEquiv.trans eActual))

omit [Algebra.IsIntegral V C] in
/-- On the right tensor factor, the global product decomposition is exactly
the canonical map into the completed local factor selected by `Q`. -/
@[simp]
theorem completedDVRIntegralExtensionLocalFactorsRingEquiv_includeRight_apply
    (x : C) (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
    let baseHat := standardDVFCompletionCompleteDVF V K
    letI : Algebra V baseHat.valuationSubring :=
      standardDVFCompletionValuationSubringAlgebra V K
    completedDVRIntegralExtensionLocalFactorsRingEquiv
        (V := V) (C := C) (K := K) (L := L)
        (Algebra.TensorProduct.includeRight x) Q =
      completedPrimeMap (L := L) Q x := by
  let p := IsLocalRing.maximalIdeal V
  have hp : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field V
  have hQ : Q.val ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot hp Q.val
  let W := Localization.AtPrime Q.val
  let : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hQ W
  let : Algebra W L :=
    localizationAtPrimeToFractionFieldAlgebra (K := L) Q.val
  let : IsFractionRing W L :=
    localizationAtPrimeToFractionField_isFractionRing (K := L) Q.val
  dsimp only [completedDVRIntegralExtensionLocalFactorsRingEquiv,
    completedPrimeMap, completedPrimeAdicEquivValuationSubring]
  simp only [RingEquiv.trans_apply, RingEquiv.piCongrRight_apply,
    AlgEquiv.coe_toRingEquiv, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
    map_one, AlgEquiv.refl_toAlgHom, AlgHom.id_apply, Algebra.TensorProduct.comm_tmul]
  have hx : completedDVRBaseChangeAlgEquiv (V := V) (C := C)
      (x ⊗ₜ[V] (1 : AdicCompletion p V)) =
      algebraMap C (∀ P : p.primesOver C,
        AdicCompletion
          (IsLocalRing.maximalIdeal (Localization.AtPrime P.val))
          (Localization.AtPrime P.val)) x :=
    (completedDVRBaseChangeAlgEquiv (V := V) (C := C)).commutes x
  rw [hx, Pi.algebraMap_apply]
  change standardDVRAdicCompletionEquivCompletionValuationSubring
      (Localization.AtPrime Q.val) L
        (AdicCompletion.of
          (IsLocalRing.maximalIdeal (Localization.AtPrime Q.val))
          (Localization.AtPrime Q.val)
          (algebraMap C (Localization.AtPrime Q.val) x)) =
    standardDVRToCompletionValuationSubringMap
      (Localization.AtPrime Q.val) L
        (algebraMap C (Localization.AtPrime Q.val) x)
  rw [standardDVRAdicCompletionEquivCompletionValuationSubring_apply_of]
  rfl

end EtaleFundamentalGroups

end
