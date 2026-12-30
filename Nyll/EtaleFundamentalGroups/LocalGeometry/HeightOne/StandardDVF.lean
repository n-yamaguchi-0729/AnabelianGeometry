/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteExtension.DVRLocalExtension
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Extensions
import StacksFrontier.RingTheory.DiscreteValuationRing.EppRamificationTransport
import StacksFrontier.RingTheory.DiscreteValuationRing.Solution

/-!
# The standard discrete valuation field attached to a DVR

A discrete valuation ring inside a chosen fraction field determines the adic
rank-one discrete valuation of that field.  This file packages that valuation
as a `DVF`, transports a local map of DVRs to an extension of the packaged
valuations, and compares the resulting `DVF` ramification index with the
original ideal-theoretic ramification index.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open Stacks.DiscreteValuationRing.EppLevelInduction

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe uV uW uK uL

/-- The rank-one discrete valuation field canonically attached to a DVR and a
chosen fraction field. -/
noncomputable def standardDVFOfDVR
    (V : Type uV) (K : Type uK)
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] :
    DVF.{uK, 0} K where
  ValueGroup := WithZero (Multiplicative ℤ)
  valuation := (IsDiscreteValuationRing.maximalIdeal V).valuation K

/-- A local map of DVRs which induces the prescribed map of fraction fields
produces an extension between their standard rank-one discrete valuations. -/
theorem standardDVFOfDVR_hasExtension
    {V : Type uV} {W : Type uW} {K : Type uK} {L : Type uL}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [Field L] [Algebra W L] [IsFractionRing W L]
    [Algebra K L]
    (f : V →+* W) [IsLocalHom f]
    (hcomm : (algebraMap W L).comp f =
      (algebraMap K L).comp (algebraMap V K)) :
    (standardDVFOfDVR V K).valuation.HasExtension
      (standardDVFOfDVR W L).valuation := by
  let base := standardDVFOfDVR V K
  let target := standardDVFOfDVR W L
  let eV : V ≃+* base.valuationSubring :=
    IsDiscreteValuationRing.equivValuationSubring (A := V) (K := K)
  let eW : W ≃+* target.valuationSubring :=
    IsDiscreteValuationRing.equivValuationSubring (A := W) (K := L)
  let f' : base.valuationSubring →+* target.valuationSubring :=
    eW.toRingHom.comp (f.comp eV.symm.toRingHom)
  let : IsLocalHom eV.symm.toRingHom :=
    IsLocalHom.of_surjective eV.symm.toRingHom eV.symm.surjective
  let : IsLocalHom eW.toRingHom :=
    IsLocalHom.of_surjective eW.toRingHom eW.surjective
  let : IsLocalHom (f.comp eV.symm.toRingHom) :=
    RingHom.isLocalHom_comp f eV.symm.toRingHom
  let : IsLocalHom f' :=
    RingHom.isLocalHom_comp eW.toRingHom (f.comp eV.symm.toRingHom)
  apply hasExtension_of_local_valuationSubring_map base.valuation target.valuation f'
  intro z
  change
    (((eW (f (eV.symm z)) : target.valuationSubring) : L)) =
      algebraMap K L (z : K)
  change algebraMap W L (f (eV.symm z)) = algebraMap K L (z : K)
  have hzcomm := DFunLike.congr_fun hcomm (eV.symm z)
  change algebraMap W L (f (eV.symm z)) =
    algebraMap K L (algebraMap V K (eV.symm z)) at hzcomm
  rw [hzcomm]
  congr 1
  change
    (((eV (eV.symm z) : base.valuationSubring) : K)) = (z : K)
  rw [RingEquiv.apply_symm_apply]

/-- The ramification index of the standard `DVF` packages is the
ideal-theoretic ramification index of the original local map of DVRs. -/
theorem standardDVFOfDVR_ramificationIndex_eq_ramificationIdx
    {V : Type uV} {W : Type uW} {K : Type uK} {L : Type uL}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [Field L] [Algebra W L] [IsFractionRing W L]
    [Algebra K L] [Algebra V W] [IsLocalHom (algebraMap V W)]
    (hcomm : (algebraMap W L).comp (algebraMap V W) =
      (algebraMap K L).comp (algebraMap V K)) :
    let base := standardDVFOfDVR V K
    let target := standardDVFOfDVR W L
    letI : base.valuation.HasExtension target.valuation :=
      standardDVFOfDVR_hasExtension (algebraMap V W) hcomm
    ramificationIndex base target =
      (IsLocalRing.maximalIdeal W).ramificationIdx V := by
  dsimp only
  let base := standardDVFOfDVR V K
  let target := standardDVFOfDVR W L
  let hExt : base.valuation.HasExtension target.valuation :=
    standardDVFOfDVR_hasExtension (algebraMap V W) hcomm
  let : base.valuation.HasExtension target.valuation := hExt
  let eV : V ≃+* base.valuationSubring :=
    IsDiscreteValuationRing.equivValuationSubring (A := V) (K := K)
  let eW : W ≃+* target.valuationSubring :=
    IsDiscreteValuationRing.equivValuationSubring (A := W) (K := L)
  have hsq (a : V) : algebraMap base.valuationSubring target.valuationSubring (eV a) =
      eW (algebraMap V W a) := by
    apply Subtype.ext
    change algebraMap K L (algebraMap V K a) = algebraMap W L (algebraMap V W a)
    exact (DFunLike.congr_fun hcomm a).symm
  exact (ramificationIdx_maximalIdeal_eq_of_ringEquiv_square eV eW hsq).symm

end EtaleFundamentalGroups

end
