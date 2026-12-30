/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.Topology.KrullDimension
public import StacksFrontier.Topology.Dimension.LocalKrullDim
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.RingTheory.Etale.Height

/-!
# Dimension of smooth schemes over fields

Apply Stacks' local dimension theorem. Taking a supremum covers the empty
scheme as well. Transporting the coefficient map to a common universe
gives the ring bound without a universe restriction on the field.
-/

@[expose] public section

universe u v

/-- Faithful flatness lifts each prime and going down bounds its height. -/
theorem Module.FaithfullyFlat.ringKrullDim_le (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] : ringKrullDim R ≤ ringKrullDim S := by
  apply (ringKrullDim_le_iff_height_le _).mpr
  intro p hp
  obtain ⟨q, hq, hov⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) p
  exact (WithBot.coe_le_coe.mpr (Ideal.height_le_height_of_liesOver_of_hasGoingDown p q)).trans
    q.height_le_ringKrullDim_of_isPrime

namespace AlgebraicGeometry.SmoothOfRelativeDimension

/-- The local dimension over a field agrees with the smooth relative dimension. -/
theorem localKrullDim_eq_over_field
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    [SmoothOfRelativeDimension n f] (x : X) : TopologicalSpace.localKrullDim X x = n := by
  rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim]
  exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field n f x

/-- The dimension bound also holds for the empty scheme. -/
theorem topologicalKrullDim_le
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    [SmoothOfRelativeDimension n f] : topologicalKrullDim X ≤ n := by
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  exact iSup_le fun x => (localKrullDim_eq_over_field f n x).le

end AlgebraicGeometry.SmoothOfRelativeDimension

open AlgebraicGeometry

/-- A standard smooth algebra over a field has dimension at most its relative dimension. -/
theorem Algebra.IsStandardSmoothOfRelativeDimension.ringKrullDim_le
    {K : Type u} [Field K] {B : Type v} [CommRing B] [Algebra K B] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n K B] : ringKrullDim B ≤ n := by
  let source : ULift.{v} K ≃+* K := ULift.ringEquiv
  let target : B ≃+* ULift.{u} B := ULift.ringEquiv.symm
  let φ := target.toRingHom.comp ((algebraMap K B).comp source.toRingHom)
  have h : (algebraMap K B).IsStandardSmoothOfRelativeDimension n := by
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    infer_instance
  have hφ : φ.IsStandardSmoothOfRelativeDimension n := by
    have first := h.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv source)
    have both := (RingHom.IsStandardSmoothOfRelativeDimension.equiv target).comp first
    rw [Nat.zero_add, Nat.add_zero] at both
    exact both
  have : SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom φ)) :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)) φ hφ)
  rw [ringKrullDim_eq_of_ringEquiv target, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact SmoothOfRelativeDimension.topologicalKrullDim_le (Spec.map (CommRingCat.ofHom φ)) n
