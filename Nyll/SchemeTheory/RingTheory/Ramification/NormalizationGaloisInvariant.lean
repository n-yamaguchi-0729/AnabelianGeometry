module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.SchemeTheory.Normalization.SubalgebraPreimage
public import Nyll.SchemeTheory.CategoryTheory.CommAlgRingMap
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Invariant.Defs

/-!
# Native Galois invariance of the actual integral closure

Use the infinite Galois fixed-field criterion on the underlying field element
and descend its integrality to the fraction field. No finiteness hypothesis on
the extension is needed.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Inertia

open SchemeTheory

universe u v w

section RawNormalizationAction

attribute [local instance] normalizationInertiaImageAction

/-- The full Galois action on the normalization has no new invariants. -/
theorem integralClosure_isInvariant_of_isGalois
    (A : Type u) (K : Type v) (F : Type w)
    [CommRing A] [IsIntegrallyClosed A] [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K] [Algebra K F] [Algebra A F]
    [IsScalarTower A K F] [IsGalois K F] :
    Algebra.IsInvariant A (integralClosure A F) Gal(F/K) :=
  ⟨fun b fixed => by
    obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (k := K) (K := F) (b : F)).mpr (fun σ =>
        (algebraMap_galRestrict_apply A σ b).symm.trans (congrArg Subtype.val (fixed σ)))
    have integral : IsIntegral A x :=
      (isIntegral_algebraMap_iff (R := A) (A := K) (B := F)).mp (hx.symm ▸
        (show IsIntegral A (b : F) from b.property))
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral integral
    exact ⟨a, Subtype.ext ((IsScalarTower.algebraMap_apply A K F a).trans hx)⟩⟩

end RawNormalizationAction

attribute [local instance] normalizationCommAlgGaloisAction

/-- Fixed native normalization elements descend by the existing literal
integrality and normality proof, along the stored coefficient map. -/
theorem normalizationCommAlg_fixed_exists_coefficient
    (A : Type u) (K : Type v) (F : Type w)
    [CommRing A] [IsIntegrallyClosed A] [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K] [Algebra K F] [Algebra A F]
    [IsScalarTower A K F] [IsGalois K F]
    (b : normalizationCommAlgCat A F) (hb : ∀ σ : Gal(F/K), σ • b = b) :
    ∃ a : A, (commAlgCoefficientMap (normalizationCommAlgCat A F)).toFun a = b :=
  (integralClosure_isInvariant_of_isGalois A K F).isInvariant b hb

/-- The actual native normalization stabilizers are open in the Krull topology. -/
theorem normalizationCommAlg_fixedSet_isOpen_krull
    (A : Type u) (K : Type v) (F : Type w)
    [CommRing A] [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K] [Algebra K F] [Algebra A F]
    [IsScalarTower A K F] [Algebra.IsAlgebraic K F]
    (b : normalizationCommAlgCat A F) : IsOpen {σ : Gal(F/K) | σ • b = b} :=
  integralClosure_fixedSet_isOpen_krull A K F b

/-- The prescribed normalization action fixes the actual coefficient map.
The restricted automorphism is an algebra equivalence over the base. -/
theorem normalizationCommAlg_action_comp_coefficient
    (A : Type u) (K : Type v) (F : Type w)
    [CommRing A] [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K] [Algebra K F] [Algebra A F]
    [IsScalarTower A K F] [IsGalois K F] (σ : Gal(F/K)) :
    (MulSemiringAction.toRingHom Gal(F/K) (normalizationCommAlgCat A F) σ).comp
        (commAlgCoefficientMap (normalizationCommAlgCat A F)) =
      commAlgCoefficientMap (normalizationCommAlgCat A F) := by
  apply RingHom.ext
  intro a
  exact (galRestrict A K F (integralClosure A F) σ).commutes a

end EtaleFundamentalGroups.Inertia
