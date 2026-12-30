/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Completions.Chosen.DVRProductCoordinate
public import Nyll.EtaleFundamentalGroups.Ramification.Product.Coordinate
import StacksFrontier.RingTheory.DiscreteValuationRing.EppRamificationTransport

/-!
# Ramification in the chosen completed DVR factor

The product decomposition of the completed finite model identifies the closed
prime selected from `Q` with the maximal ideal in the `Q`-coordinate.  This
file combines that identification with flat base-change invariance of
ramification to compare the completed local DVR directly with the original
normalization prime.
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

/-- The maximal ideal of the completed local DVR selected by `Q` has the
same ramification index as `Q` over the original DVR. -/
theorem completedPrimeValuationSubring_ramificationIdx_eq
    (Q : (IsLocalRing.maximalIdeal V).primesOver C) :
    let H := standardDVFCompletionCompleteDVF V K
    let Vhat := H.valuationSubring
    let A := completedPrimeValuationSubring (L := L) Q
    let : Algebra V Vhat :=
      standardDVFCompletionValuationSubringAlgebra V K
    letI : Algebra Vhat A :=
      completedPrimeValuationSubringCompletionAlgebra
        (V := V) (C := C) (K := K) (L := L) Q
    (IsLocalRing.maximalIdeal A).ramificationIdx Vhat =
      Q.val.ramificationIdx V := by
  classical
  intro H Vhat selectedA algebraVVhat
  let p := IsLocalRing.maximalIdeal V
  let A := fun Q' : p.primesOver C =>
    completedPrimeValuationSubring (L := L) Q'
  let : IsLocalHom (algebraMap V Vhat) :=
    standardDVRToCompletion_isLocalHom V K
  let : Module.FaithfullyFlat V Vhat :=
    standardDVRCompletionValuationSubring_faithfullyFlat
      (V := V) (K := K)
  let U := Vhat ⊗[V] C
  let : Algebra Vhat U := Algebra.TensorProduct.leftAlgebra
  let : ∀ Q', Algebra Vhat (A Q') := fun Q' =>
    completedPrimeValuationSubringCompletionAlgebra
      (V := V) (C := C) (K := K) (L := L) Q'
  let E := completedDVRIntegralExtensionLocalFactorsRingEquiv
    (V := V) (C := C) (K := K) (L := L)
  let P := completedBaseChangeChosenPrime
    (R := V) (R' := Vhat) Q.val
  let hmax := standardDVRToCompletion_maximalIdeal_map_eq V K
  let hres := standardDVRToCompletion_residueFieldMap_bijective V K
  have hPmap :=
    (completedBaseChangeChosenPrimes_map_localFactors
      (V := V) (C := C) (K := K) (L := L) Q).1
  have hP : ringEquivProductCoordinatePrime A Q E = P := by
    change (productCoordinatePrime A Q).comap E.toRingHom = P
    rw [← hPmap, Ideal.comap_map_of_bijective E.toRingHom E.bijective]
  have hcoordinate :=
    ringEquivProductCoordinatePrime_ramificationIdx_eq
      (R := Vhat) A E Q
  have hbase := completedBaseChangeChosenPrime_ramificationIdx_eq
    (R := V) (R' := Vhat) hmax hres Q.val
  calc
    (IsLocalRing.maximalIdeal (A Q)).ramificationIdx Vhat =
        (ringEquivProductCoordinatePrime A Q E).ramificationIdx Vhat :=
      hcoordinate.symm
    _ = P.ramificationIdx Vhat := by rw [hP]
    _ = Q.val.ramificationIdx V := hbase

section ChosenTensorNormalization

variable [Algebra V L] [IsScalarTower V C L]
variable [Algebra K L] [IsScalarTower V K L]

/-- The maximal ideal in the normalization of the chosen completed generic
component has the original ramification index at `Q`. -/
theorem completedGenericTensorChosenIntegralClosure_ramificationIdx_eq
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
    let B := integralClosure Vhat (GenericTensorFieldComponent m)
    let e := completedGenericTensorChosenIntegralClosureAlgEquiv
      (V := V) (C := C) (K := K) (L := L) Q
    let : IsLocalRing B := e.symm.toRingEquiv.isLocalRing
    (IsLocalRing.maximalIdeal B).ramificationIdx Vhat =
      Q.val.ramificationIdx V := by
  classical
  intro H Vhat Khat A algebraVVhat localHomVVhat faithfullyFlatVVhat algebraKKhat
    algebraVKhat smulKKhat smulVKhat towerVKKhat towerVVhatKhat algebraVhatA hmax hres m B e localB
  calc
    (IsLocalRing.maximalIdeal B).ramificationIdx Vhat =
        (IsLocalRing.maximalIdeal (A Q)).ramificationIdx Vhat := by
      rw [← IsLocalRing.map_ringEquiv_maximalIdeal e.toRingEquiv]
      exact
        Stacks.DiscreteValuationRing.EppLevelInduction.ramificationIdx_map
          (RingEquiv.refl Vhat) e.toRingEquiv (fun x ↦ (e.commutes x).symm)
          (IsLocalRing.maximalIdeal B)
    _ = Q.val.ramificationIdx V :=
      completedPrimeValuationSubring_ramificationIdx_eq
        (V := V) (C := C) (K := K) (L := L) Q

end ChosenTensorNormalization

end EtaleFundamentalGroups

end
