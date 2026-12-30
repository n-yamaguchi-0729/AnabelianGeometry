/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.FiniteGroupFunctions
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Unramified.Finite

/-! # A finite flat morphism to the actual constant quotient -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace HopfAlgebra

variable {R B P : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Flat R B]
  [Finite P]

local notation "k" => IsLocalRing.ResidueField R

/-- The actual lifted constant quotient of a finite flat multiplication
kernel is finite, flat and surjective on spectra. -/
theorem spec_constantKernelQuotient_finite_flat_surjective
    (q : (P → R) →ₐ[R] B) (v : P → ((k ⊗[R] B) →ₐ[k] k))
    (hq : ∀ (x : P) (a : P → R), v x (1 ⊗ₜ[R] q a) = algebraMap R k (a x)) :
    let π := Spec.map (CommRingCat.ofHom q.toRingHom)
    IsFinite π ∧ Flat π ∧ Surjective π := by
  intro π
  classical
  let : Fintype P := Fintype.ofFinite P
  have hqinj : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro a ha
    funext x
    let δ : P → R := Pi.single x 1
    have hδ : q δ ≠ 0 := by
      intro hz
      have h := hq x δ
      rw [hz, TensorProduct.tmul_zero, map_zero] at h
      have hval : δ x = 1 := by simp only [δ, Pi.single_eq_same]
      rw [hval, map_one] at h
      exact zero_ne_one h
    have hmul : a * δ = (a x) • δ := by
      funext y
      by_cases h : y = x
      · subst y
        simp only [Pi.mul_apply, Pi.smul_apply, δ, Pi.single_eq_same, smul_eq_mul]
      · simp only [Pi.mul_apply, Pi.smul_apply, δ, Pi.single_eq_of_ne h, mul_zero, smul_zero]
    have hz : (a x) • q δ = 0 := by
      rw [← map_smul q, ← hmul, map_mul, ha, zero_mul]
    exact (smul_eq_zero.mp hz).resolve_right hδ
  let A := P → R
  let : Algebra A B := q.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algHom q
  have hfinite : q.toRingHom.Finite := by
    change (algebraMap A B).Finite
    exact RingHom.finite_algebraMap.mpr (Module.Finite.of_restrictScalars_finite R A B)
  have hflat : q.toRingHom.Flat := by
    change (algebraMap A B).Flat
    exact RingHom.flat_algebraMap_iff.mpr (Algebra.FormallyUnramified.flat_of_restrictScalars R A B)
  exact ⟨(IsFinite.SpecMap_iff _).mpr hfinite,
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hflat,
    ⟨hfinite.to_isIntegral.comap_surjective hqinj⟩⟩

end HopfAlgebra
