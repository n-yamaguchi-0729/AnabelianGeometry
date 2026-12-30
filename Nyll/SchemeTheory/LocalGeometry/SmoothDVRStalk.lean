/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE

/-!
# Normal and discrete valuation stalks of smooth schemes over a DVR
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology

universe u

/-- Every stalk of a smooth scheme over a DVR is an integrally closed domain. -/
theorem AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] (x : T) :
    IsDomain (T.presheaf.stalk x) ∧ IsIntegrallyClosed (T.presheaf.stalk x) := by
  have : IsNormal (Spec (CommRingCat.of R)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed R)
  have h := isNormal_of_smooth_of_isAffine t
  exact ⟨h.stalk_isDomain x, h.stalk_normal x⟩

theorem _root_.AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (η : T) (hηs : t.base η = IsLocalRing.closedPoint R)
    (hgen : ∀ y : T, y ⤳ η → t.base y = IsLocalRing.closedPoint R → y = η) :
    ∃ _ : IsDomain (T.presheaf.stalk η), IsDiscreteValuationRing (T.presheaf.stalk η) := by
  obtain ⟨hdom, hclosed⟩ :=
    Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R t η
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have hmax : IsMax (t.asFiber η) := by
    intro y hy
    change y ⤳ t.asFiber η at hy
    have hs := hy.map (t.fiberι (t η)).continuous
    rw [t.fiberι_asFiber] at hs
    have hbase : t ((t.fiberι (t η)) y) = t η :=
      (t.fiberHomeo (t η) y).property
    have heq := hgen ((t.fiberι (t η)) y) hs (hbase.trans hηs)
    exact le_of_eq ((t.fiberι (t η)).isEmbedding.injective (heq.trans (t.fiberι_asFiber η).symm))
  have hfibre : ringKrullDim ((t.fiber (t η)).presheaf.stalk (t.asFiber η)) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hmax]
    rfl
  have hdimBase : ringKrullDim ((Spec (CommRingCat.of R)).presheaf.stalk (t η)) = 1 := by
    rw [hηs, ringKrullDim_eq_of_ringEquiv (stalkClosedPointIso
      (CommRingCat.of R)).commRingCatIsoToRingEquiv]
    exact IsDiscreteValuationRing.ringKrullDim_eq_one R
  have hdim := ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat t η
  rw [hfibre, add_zero, hdimBase] at hdim
  have hlocal : IsNoetherianRing (T.presheaf.stalk η) ∧ IsLocalRing (T.presheaf.stalk η) ∧
      IsDomain (T.presheaf.stalk η) ∧ IsIntegrallyClosed (T.presheaf.stalk η) ∧
      ringKrullDim (T.presheaf.stalk η) = 1 :=
    ⟨inferInstance, inferInstance, hdom, hclosed, hdim⟩
  exact ((isDiscreteValuationRing_tfae (T.presheaf.stalk η)).out 5 1).mp hlocal
