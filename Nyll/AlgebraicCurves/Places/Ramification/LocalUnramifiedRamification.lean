/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEqMem
public import Mathlib.RingTheory.Unramified.LocalRing

import Mathlib.RingTheory.Flat.TorsionFree
import StacksFrontier.RingTheory.DiscreteValuationRing.Unramified

/-! # Orders along unramified local maps

The field embedding makes the local map injective, hence flat over the source DVR.
The Stacks result for formally unramified local maps then transports a uniformizer.
-/

@[expose] public section

namespace AlgebraicCurve.Place

theorem ramificationIndexAlong_eq_one_of_local_map
    {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (φ : F →ₐ[K] E) (hφ : φ.toRingHom.IsIntegral)
    (v : Place K F) (w : Place K E)
    {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (eA : A ≃+* ↥v.toValuationSubring)
    (eB : B ≃+* ↥w.toValuationSubring)
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B]
    (hcompat : ∀ x : A, ((eB (algebraMap A B x) : ↥w.toValuationSubring) : E) =
      φ ((eA x : ↥v.toValuationSubring) : F)) :
    ramificationIndexAlong φ w = 1 := by
  have : IsDomain A := Function.Injective.isDomain eA.toRingHom eA.injective
  have : IsDomain B := Function.Injective.isDomain eB.toRingHom eB.injective
  have : IsDiscreteValuationRing A :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eA.symm
  have injective : Function.Injective (algebraMap A B) := by
    intro x y eq
    apply eA.injective
    apply Subtype.ext
    apply φ.injective
    erw [← hcompat, ← hcompat, eq]
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr injective
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨_, _, mapped, _⟩ :=
    IsDiscreteValuationRing.of_formallyUnramified (A := A) (S := B) ht
  have prime : Irreducible (eB (algebraMap A B t)) :=
    (MulEquiv.irreducible_iff eB).mpr mapped
  let : Algebra F E := algebraAlong φ
  have : IsScalarTower K F E := isScalarTower_along φ
  have : Algebra.IsIntegral F E := isIntegral_along φ hφ
  apply w.ramificationIndex_eq_one_of_ord_algebraMap_eq_one (F := F) (t := (eA t : F))
  change w.ord (φ (eA t : F)) = 1
  rw [← hcompat]
  exact w.ord_coe_irreducible prime

theorem restrictAlong_eq_of_local_map
    {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (φ : F →ₐ[K] E) (hφ : φ.toRingHom.IsIntegral)
    (v : Place K F) (w : Place K E)
    {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (eA : A ≃+* ↥v.toValuationSubring)
    (eB : B ≃+* ↥w.toValuationSubring)
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B]
    (hcompat : ∀ x : A, ((eB (algebraMap A B x) : ↥w.toValuationSubring) : E) =
      φ ((eA x : ↥v.toValuationSubring) : F)) :
    w.restrictAlong φ hφ = v := by
  have inclusion : v.toValuationSubring ≤ (w.restrictAlong φ hφ).toValuationSubring := by
    intro x hx
    obtain ⟨a, ha⟩ := eA.surjective ⟨x, hx⟩
    have eq : (eA a : F) = x := congrArg Subtype.val ha
    change φ x ∈ w.toValuationSubring
    rw [← eq, ← hcompat]
    exact (eB (algebraMap A B a)).property
  exact Place.ext (ValuationSubring.eq_of_le_of_ne_top _ inclusion
    (w.restrictAlong φ hφ).ne_top').symm

theorem ord_dvd_of_local_unramified_root
    {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (φ : F →ₐ[K] E) (hφ : φ.toRingHom.IsIntegral)
    (v : Place K F) (w : Place K E)
    {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (eA : A ≃+* ↥v.toValuationSubring)
    (eB : B ≃+* ↥w.toValuationSubring)
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B]
    (hcompat : ∀ x : A, ((eB (algebraMap A B x) : ↥w.toValuationSubring) : E) =
      φ ((eA x : ↥v.toValuationSubring) : F))
    (a : F) (b : E) (n : ℕ) (hb : b ^ n = φ a) :
    (n : ℤ) ∣ v.ord a := by
  refine ⟨w.ord b, ?_⟩
  calc
    v.ord a = w.ord (φ a) := by
      rw [ord_restrictAlong φ hφ, ramificationIndexAlong_eq_one_of_local_map φ hφ v w eA eB hcompat,
        restrictAlong_eq_of_local_map φ hφ v w eA eB hcompat, Nat.cast_one, one_mul]
    _ = (n : ℤ) * w.ord b := by rw [← hb, ← zpow_natCast, w.ord_zpow]

end AlgebraicCurve.Place
