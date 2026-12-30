/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Mathlib.Tactic.Ring
import StacksFrontier.RingTheory.Invariant.InertiaUnderLocalization

/-!
# Original normalization inertia over an actual localized base

The localization model is arbitrary, so the theorem applies directly to
the local ring of a scheme with its actual germ map. The normalization
inclusion is the literal inclusion of integral elements in the same field,
and both actions are the original integral-closure Galois actions.

Stacks Tag 0BTD gives a maximal ideal contracting to the chosen prime.
Extension of the contraction identifies it with the specified image ideal.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Inertia

universe u v w z

/-- The literal normalization inclusion induced by an extension of the
base ring inside the same ambient ring. -/
def normalizationBaseLocalizationRingMap
    (A : Type u) (R : Type v) (L : Type w)
    [CommRing A] [CommRing R] [CommRing L]
    [Algebra A R] [Algebra A L] [Algebra R L] [IsScalarTower A R L] :
    integralClosure A L →+* integralClosure R L where
  toFun b := ⟨b.val, b.property.tower_top⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

attribute [local instance] normalizationInertiaImageAction

/-- Passing to the actual local ring of the base preserves original
normalization inertia. The prime over the chosen base prime becomes
maximal, and the Galois subgroup stays literally the same. -/
theorem originalNormalizationInertia_eq_of_primeLocalization
    (A : Type u) (R : Type v) (K : Type w) (L : Type z)
    [CommRing A] [CommRing R] [IsLocalRing R] [Field K] [Field L]
    [Algebra A R] [Algebra A K] [Algebra R K]
    [IsFractionRing A K] [IsFractionRing R K]
    [Algebra K L] [Algebra A L] [Algebra R L]
    [IsScalarTower A K L] [IsScalarTower R K L] [IsScalarTower A R L]
    [IsGalois K L]
    (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime R P]
    (Q : Ideal (integralClosure A L)) [Q.IsPrime] [Q.LiesOver P] :
    let q := Q.map (normalizationBaseLocalizationRingMap A R L)
    q.IsMaximal ∧ Q.inertia Gal(L/K) = q.inertia Gal(L/K) := by
  intro q
  let B := integralClosure A L
  let C := integralClosure R L
  let f : B →+* C := normalizationBaseLocalizationRingMap A R L
  let : Algebra B C := f.toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A R C :=
    IsScalarTower.of_algebraMap_eq fun a =>
      Subtype.ext (IsScalarTower.algebraMap_apply A R L a)
  let M := Algebra.algebraMapSubmonoid B P.primeCompl
  have : IsLocalization (Algebra.algebraMapSubmonoid L P.primeCompl) L :=
    IsLocalization.of_le_isUnit fun y hy => by
      obtain ⟨a, ha, rfl⟩ := hy
      change IsUnit (algebraMap A L a)
      rw [isUnit_iff_ne_zero, IsScalarTower.algebraMap_apply A K L,
        map_ne_zero_iff _ (algebraMap K L).injective,
        map_ne_zero_iff _ (IsFractionRing.injective A K)]
      exact fun h => ha (h ▸ P.zero_mem)
  have : IsLocalization M C :=
    IsLocalization.integralClosure (R := A) (S := L) (Rf := R) (Sf := L) P.primeCompl
  obtain ⟨T, maximal, _, contraction⟩ :=
    Ideal.exists_isMaximal_comap_eq_of_isLocalization P R C Q
  have image : q = T := by
    change Q.map (algebraMap B C) = T
    rw [← contraction]
    exact IsLocalization.map_under M C T
  have hmap_smul (σ : Gal(L/K)) (b : B) :
      algebraMap B C (σ • b) = σ • algebraMap B C b := by
    apply Subtype.ext
    change algebraMap B L (galRestrict A K L B σ b) =
      algebraMap C L (galRestrict R K L C σ (algebraMap B C b))
    rw [algebraMap_galRestrict_apply A, algebraMap_galRestrict_apply R]
    rfl
  rw [image]
  refine ⟨maximal, ?_⟩
  rw [← contraction]
  exact Ideal.inertia_comap_of_isLocalization M hmap_smul T

end EtaleFundamentalGroups.Inertia
