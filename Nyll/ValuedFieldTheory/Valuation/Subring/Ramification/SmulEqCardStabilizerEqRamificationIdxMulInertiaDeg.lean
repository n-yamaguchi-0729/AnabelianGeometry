/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Nyll.ValuedFieldTheory.Valuation.Subring.Ramification.RamificationAtCenter
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.InvariantRing

/-! # Decomposition groups of valuations via their centers -/

@[expose] public section

open IsDedekindDomain IsLocalRing
open scoped Pointwise

namespace ValuationSubring.DVR

section Galois

variable {C M : Type*} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [Field M] [Algebra C M]
variable (K : Type*) [Field K] [Algebra C K] [IsFractionRing C K]
  [Algebra K M] [IsScalarTower C K M] [FiniteDimensional K M] [IsGalois K M]

/-- The stabilizer of a prime in the finite Galois normalization has order equal to the
ramification index times the full residue degree. -/
theorem card_stabilizer_normalization (P : Ideal (integralClosure C M)) [P.IsPrime]
    [P.LiesOver (maximalIdeal C)] :
    let := IsIntegralClosure.MulSemiringAction C K M (integralClosure C M)
    Nat.card (MulAction.stabilizer (M ≃ₐ[K] M) P) =
      P.ramificationIdx C * P.inertiaDeg C := by
  intro _
  let R := ↥(integralClosure C M)
  let : IsFractionRing R M := integralClosure.isFractionRing_of_finite_extension K M
  let : Module.Finite C R := IsIntegralClosure.finite C K M R
  have : Module.IsTorsionFree C R := isTorsionFree_integralClosure K
  have : Module.Flat C R := inferInstance
  have : IsGaloisGroup (M ≃ₐ[K] M) C R := IsGaloisGroup.of_isFractionRing _ _ _ K M
  have : Finite (M ≃ₐ[K] M) := IsGaloisGroup.finite (M ≃ₐ[K] M) C R
  exact IsDiscreteValuationRing.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg
    C R (M ≃ₐ[K] M) P

end Galois

section Transport

variable {C K M : Type*} [CommRing C] [IsLocalRing C] [Field K] [Field M]
  [Algebra C K] [Algebra K M] [Algebra C M] [IsScalarTower C K M]

private theorem smul_eq_comap_inverse (σ : M ≃ₐ[K] M) (V : ValuationSubring M) :
    σ • V = V.comap σ.symm.toRingHom := by
  ext x
  exact ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem

private theorem over_smul (σ : M ≃ₐ[K] M) (V : ValuationSubring M) (h : Over C V) :
    Over C (σ • V) := by
  rw [smul_eq_comap_inverse]
  refine h.comap σ.symm.toRingHom fun c ↦ ?_
  change σ.symm (algebraMap C M c) = algebraMap C M c
  rw [IsScalarTower.algebraMap_apply C K M, AlgEquiv.commutes]

omit [IsLocalRing C] in
/-- Acting by a relative automorphism transports the center on the normalization. -/
theorem center_smul [IsFractionRing C K] [Algebra.IsAlgebraic K M] (σ : M ≃ₐ[K] M)
    (V : ValuationSubring M) (h : ∀ c : C, algebraMap C M c ∈ V)
    (hσ : ∀ c : C, algebraMap C M c ∈ σ • V) :
    let := IsIntegralClosure.MulSemiringAction C K M (integralClosure C M)
    center (σ • V) hσ = σ • center V h := by
  intro _
  rw [Ideal.pointwise_smul_eq_comap]
  ext s
  refine (mem_center_iff _ _ _).trans ?_
  rw [Ideal.mem_comap, mem_center_iff]
  change (s : M) ∈ (σ • V).nonunits ↔ ((σ⁻¹ • s : integralClosure C M) : M) ∈ V.nonunits
  have he : ((σ⁻¹ • s : integralClosure C M) : M) = σ.symm (s : M) :=
    algebraMap_galRestrict_apply C σ⁻¹ s
  rw [he, smul_eq_comap_inverse]
  exact ValuationSubring.mem_nonunits_comap_iff V σ.symm.toRingHom (s : M)

end Transport

end ValuationSubring.DVR

open ValuationSubring.DVR in
theorem ValuationSubring.exists_smul_eq_and_card_stabilizer_eq_ramificationIdx_mul_inertiaDeg
    {C : Type*} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    (K : Type*) [Field K] [Algebra C K] [IsFractionRing C K]
    {M : Type*} [Field M] [Algebra K M] [Algebra C M] [IsScalarTower C K M]
    [FiniteDimensional K M] [IsGalois K M]
    (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ maximalIdeal C) :
    (∀ V' : ValuationSubring M, (∀ c : C, algebraMap C M c ∈ V') →
        (∀ c : C, algebraMap C M c ∈ V'.nonunits ↔ c ∈ maximalIdeal C) →
        ∃ g : M ≃ₐ[K] M, g • V' = V) ∧
    Nat.card ↥(V.decompositionSubgroup K) =
      (letI : Algebra C ↥V := ((algebraMap C M).codRestrict V hCV).toAlgebra
       (maximalIdeal ↥V).ramificationIdx C *
         (maximalIdeal ↥V).inertiaDeg C) := by
  let R := ↥(integralClosure C M)
  let : IsFractionRing R M := integralClosure.isFractionRing_of_finite_extension K M
  let : IsDedekindDomain R := integralClosure.isDedekindDomain C K M
  let : MulSemiringAction (M ≃ₐ[K] M) R := IsIntegralClosure.MulSemiringAction C K M R
  let h : Over C V := ⟨hCV, hCVmax⟩
  let P := primeAtCenter K V h
  have hstab : V.decompositionSubgroup K = MulAction.stabilizer (M ≃ₐ[K] M) P.asIdeal := by
    ext σ
    change σ • V = V ↔ σ • P.asIdeal = P.asIdeal
    rw [eq_iff_center_eq K (σ • V) V (over_smul σ V h) h,
      center_smul σ V h.mem (over_smul σ V h).mem]
    rfl
  refine ⟨?_, ?_⟩
  · intro V' hCV' hCV'max
    let h' : Over C V' := ⟨hCV', hCV'max⟩
    let Q := primeAtCenter K V' h'
    obtain ⟨σ, hσ⟩ := IsDiscreteValuationRing.galAction_transitive_on_maximalIdeals_integralClosure
      C K M Q.asIdeal P.asIdeal Q.isMaximal P.isMaximal
    refine ⟨σ, (eq_iff_center_eq K (σ • V') V (over_smul σ V' h') h).2 ?_⟩
    rw [center_smul σ V' h'.mem (over_smul σ V' h').mem]
    exact hσ
  · have : P.asIdeal.LiesOver (maximalIdeal C) := liesOver_maximalIdeal P
    have : Module.IsTorsionFree C R := isTorsionFree_integralClosure K
    rw [hstab, card_stabilizer_normalization K P.asIdeal]
    exact (ramificationIdx_mul_inertiaDeg_eq_center K V h).symm
