/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Invariant.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Index

import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition
import Nyll.AlgebraicCurves.Places.Ramification.PlaceFiberCenterEquivariance
import Nyll.ValuedFieldTheory.Valuation.Subring.Ramification.SmulEqCardStabilizerEqRamificationIdxMulInertiaDeg

/-!
# Place exists alg Equiv smul eq of restrict eq
-/

@[expose] public section

namespace AlgebraicCurve.Place

open scoped Pointwise

/-- The relative Galois group acts transitively on places with the same restriction. -/
theorem exists_algEquiv_smul_eq_of_restrict_eq {K F' M : Type*} [Field K] [Field F'] [Field M]
    [Algebra K F'] [Algebra K M] [Algebra F' M] [IsScalarTower K F' M]
    [FiniteDimensional F' M] [IsGalois F' M] (W W' : Place K M)
    (h : W'.restrict F' = W.restrict F') :
    ∃ σ : M ≃ₐ[F'] M, SemilinearAut.ofAlgAut (σ.restrictScalars K) • W = W' := by
  let v := W.restrict F'
  have hW : ValuationSubring.DVR.Over v.toValuationSubring W.toValuationSubring :=
    over_of_restrict_eq rfl
  have hW' := over_of_restrict_eq h
  have ht := (ValuationSubring.exists_smul_eq_and_card_stabilizer_eq_ramificationIdx_mul_inertiaDeg
    F' W'.toValuationSubring hW'.mem hW'.nonunit_iff).1
  obtain ⟨σ, hσ⟩ := ht W.toValuationSubring hW.mem hW.nonunit_iff
  exact ⟨σ, Place.ext hσ⟩

end AlgebraicCurve.Place

namespace AlgEquiv

section Tower

variable {F L M : Type*} [Field F] [Field L] [Field M]
  [Algebra F L] [Algebra F M] [Algebra L M] [IsScalarTower F L M]

/-- An automorphism lies in the image of scalar restriction exactly when it fixes the
intermediate field. -/
theorem mem_range_restrictScalarsHom_iff {g : M ≃ₐ[F] M} :
    g ∈ (restrictScalarsHom F (S := L) (A := M)).range ↔
      ∀ x : L, g (algebraMap L M x) = algebraMap L M x := by
  constructor
  · rintro ⟨σ, rfl⟩ x
    exact σ.commutes x
  · intro h
    exact ⟨AlgEquiv.ofCommutes (e := (g : M ≃+* M)) h, AlgEquiv.ext fun _ => rfl⟩

/-- The index of the subgroup fixing the intermediate field is its degree over the base. -/
theorem index_range_restrictScalarsHom [FiniteDimensional F M] [IsGalois F M]
    [FiniteDimensional L M] [IsGalois L M] :
    (restrictScalarsHom F (S := L) (A := M)).range.index = Module.finrank F L := by
  have h := Subgroup.card_mul_index (restrictScalarsHom F (S := L) (A := M)).range
  have hcard : Nat.card (restrictScalarsHom F (S := L) (A := M)).range = Nat.card (M ≃ₐ[L] M) :=
    Nat.card_range_of_injective (restrictScalarsHom_injective (R := F) (S := L) (A := M))
  rw [hcard, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank] at h
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := L) (M := M))
  rw [h, ← Module.finrank_mul_finrank F L M, mul_comm]

end Tower

/-- An automorphism fixes a compositum if and only if it fixes both generating fields. -/
theorem inf_range_restrictScalarsHom_eq_of_adjoin_eq_top
    {F F₁ F₂ E M : Type*} [Field F] [Field F₁] [Field F₂] [Field E] [Field M]
    [Algebra F F₁] [Algebra F F₂] [Algebra F E] [Algebra F M]
    [Algebra F₁ E] [Algebra F₂ E] [Algebra F₁ M] [Algebra F₂ M] [Algebra E M]
    [IsScalarTower F F₁ M] [IsScalarTower F F₂ M] [IsScalarTower F E M]
    [IsScalarTower F₁ E M] [IsScalarTower F₂ E M]
    (hgen : Algebra.adjoin F (Set.range (algebraMap F₁ E) ∪ Set.range (algebraMap F₂ E)) = ⊤) :
    (restrictScalarsHom F (S := F₁) (A := M)).range ⊓
        (restrictScalarsHom F (S := F₂) (A := M)).range =
      (restrictScalarsHom F (S := E) (A := M)).range := by
  ext g
  rw [Subgroup.mem_inf, mem_range_restrictScalarsHom_iff, mem_range_restrictScalarsHom_iff,
    mem_range_restrictScalarsHom_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ z
    let φ : E →ₐ[F] M := (g : M →ₐ[F] M).comp (IsScalarTower.toAlgHom F E M)
    let ψ : E →ₐ[F] M := IsScalarTower.toAlgHom F E M
    have hφ : φ = ψ := by
      apply AlgHom.ext_of_adjoin_eq_top hgen
      rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · change g (algebraMap E M (algebraMap F₁ E y)) = algebraMap E M (algebraMap F₁ E y)
        rw [← IsScalarTower.algebraMap_apply]
        exact h₁ y
      · change g (algebraMap E M (algebraMap F₂ E y)) = algebraMap E M (algebraMap F₂ E y)
        rw [← IsScalarTower.algebraMap_apply]
        exact h₂ y
    exact AlgHom.congr_fun hφ z
  · intro h
    exact ⟨fun y => by rw [IsScalarTower.algebraMap_apply F₁ E M, h],
      fun y => by rw [IsScalarTower.algebraMap_apply F₂ E M, h]⟩

end AlgEquiv

namespace MulAction

/-- The image of a subgroup orbit inside a larger orbit is its orbit in the original space. -/
theorem val_image_orbit_subgroup {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) {a : X} (x : orbit G a) :
    Subtype.val '' orbit H x = orbit H (x : X) :=
  (Set.range_comp _ _).symm

end MulAction

namespace AlgebraicCurve.Place

attribute [local instance] galoisPlaceAction

/-- The Galois orbit of a place is the fibre of its restriction. -/
theorem orbit_galois_eq_fiberOver
    {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] [IsGalois F L] (w : Place k L) :
    MulAction.orbit (L ≃ₐ[F] L) w = (w.restrict F).fiberOver L := by
  ext z
  rw [MulAction.mem_orbit_iff, Finset.mem_coe, Place.mem_fiberOver]
  constructor
  · rintro ⟨σ, rfl⟩
    exact Place.restrict_ofAlgAut_smul σ w
  · intro h
    exact Place.exists_algEquiv_smul_eq_of_restrict_eq w z h


/-- Over an intermediate field, the orbit of its embedded Galois group is the fibre of
restriction to that field. -/
theorem orbit_restrictScalars_eq_fiberOver
    {k F L M : Type*} [Field k] [Field F] [Field L] [Field M]
    [Algebra k F] [Algebra k L] [Algebra k M] [Algebra F L] [Algebra F M] [Algebra L M]
    [IsScalarTower k F M] [IsScalarTower k L M] [IsScalarTower F L M]
    [FiniteDimensional L M] [IsGalois L M] (w : Place k M) :
    MulAction.orbit (AlgEquiv.restrictScalarsHom F (S := L) (A := M)).range w =
      (w.restrict L).fiberOver M := by
  ext z
  rw [MulAction.mem_orbit_iff, Finset.mem_coe, Place.mem_fiberOver]
  constructor
  · rintro ⟨⟨_, σ, rfl⟩, rfl⟩
    exact Place.restrict_ofAlgAut_smul σ w
  · intro h
    obtain ⟨σ, hσ⟩ := Place.exists_algEquiv_smul_eq_of_restrict_eq w z h
    exact ⟨⟨σ.restrictScalars F, σ, rfl⟩, hσ⟩

end AlgebraicCurve.Place

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
