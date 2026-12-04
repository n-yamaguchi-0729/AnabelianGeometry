/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.OriginalTameRamification

/-!
# Tame normalization indices descend through finite field towers

Every original lower normalization prime lifts to an upper one. The actual ideal-index tower
formula makes the lower index divide the upper index. This removes a Galois hypothesis by
applying a proved tame Galois domination while retaining the original lower field and
normalization.
-/

@[expose] public section

noncomputable section

namespace SchemeTheory

open EtaleFundamentalGroups.Inertia

/-- Prime-to-`p` ramification of the upper original finite normalization
implies the same for the original lower normalization, with no Galois hypothesis. -/
theorem coprime_normalization_ramification_descends
    (A K L E : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Field E]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    [Algebra A L] [Algebra A E] [IsScalarTower A K L] [IsScalarTower A K E]
    [IsScalarTower A L E]
    [FiniteDimensional K L] [FiniteDimensional K E]
    [Algebra.IsSeparable K L] [Algebra.IsSeparable K E]
    (p : ℕ)
    (htame : ∀ (Q : Ideal (integralClosure A E)) [Q.IsMaximal],
      p.Coprime ((IsLocalRing.maximalIdeal A).ramificationIdx' Q))
    (q : Ideal (integralClosure A L)) [q.IsMaximal] :
    p.Coprime ((IsLocalRing.maximalIdeal A).ramificationIdx' q) := by
  let B := integralClosure A L
  let C := integralClosure A E
  have : IsDedekindDomain B := nativeFieldNormalization_isDedekindDomain A K L
  have : IsDedekindDomain C := nativeFieldNormalization_isDedekindDomain A K E
  have : Module.IsTorsionFree A B := nativeFieldNormalization_isTorsionFree A K L
  have : Module.IsTorsionFree A C := nativeFieldNormalization_isTorsionFree A K E
  let f : B →ₐ[A] C := (IsScalarTower.toAlgHom A L E).mapIntegralClosure
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply (algebraMap L E).injective
    exact congrArg (fun z : C => (z : E)) hxy
  let : Algebra B C := f.toRingHom.toAlgebra
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective B C).mpr hf
  have : IsScalarTower A B C :=
    IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  have : Algebra.IsIntegral B C := Algebra.IsIntegral.tower_top A
  have : q.LiesOver (IsLocalRing.maximalIdeal A) :=
    by
      have hmax : (q.under A).IsMaximal :=
        Ideal.isMaximal_under_of_isIntegral_of_isMaximal q
      exact ⟨(IsLocalRing.eq_maximalIdeal hmax).symm⟩
  have hqne : q ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field A) q
  obtain ⟨Q, hQ, hcontract⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := C) q (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap B C)).mp hf]
      exact bot_le)
  have : Q.IsMaximal := hQ
  have hle : q.map (algebraMap B C) ≤ Q :=
    Ideal.map_le_iff_le_comap.mpr hcontract.symm.le
  have hidx := Ideal.ramificationIdx'_algebra_tower
    (p := IsLocalRing.maximalIdeal A) (P := q) (Q := Q)
    (Ideal.map_ne_bot_of_ne_bot hqne)
    (Ideal.map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field A)) hle
  exact (htame Q).of_dvd_right ⟨q.ramificationIdx' Q, hidx⟩

end SchemeTheory
