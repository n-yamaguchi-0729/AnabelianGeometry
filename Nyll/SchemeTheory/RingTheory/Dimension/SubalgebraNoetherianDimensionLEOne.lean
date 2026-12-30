/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import StacksFrontier.RingTheory.KrullAkizuki.IntermediateRingNoetherian

/-! # Krull–Akizuki bounds for intermediate algebras -/

@[expose] public section

open scoped Pointwise

/-- Intermediate algebras in a finite extension of the fraction field of a
Noetherian domain of dimension at most one satisfy the Krull–Akizuki bounds. -/
theorem Subalgebra.isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite
    {A K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]
    (B : Subalgebra A L) :
    IsNoetherianRing B ∧ Ring.DimensionLEOne B ∧
      ∀ J : Ideal B, J ≠ ⊥ → IsFiniteLength A (B ⧸ J) := by
  let : Algebra A (↥B.toSubring) := (inferInstance : Algebra A B)
  let : IsScalarTower A (↥B.toSubring) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have meetBase (J : Ideal B) (hJ : J ≠ ⊥) :
      ∃ x : A, x ≠ 0 ∧ algebraMap A B x ∈ J :=
    exists_nonzero_mem_of_ne_bot A K L B.toSubring J hJ
  have principalLength {x : A} (hx : x ≠ 0) :
      IsFiniteLength A (B ⧸ Ideal.span {algebraMap A B x}) := by
    let I : Ideal B := Ideal.span {algebraMap A B x}
    have hI : I.restrictScalars A = (x • ⊤ : Submodule A B) := by
      ext b
      simp only [I, Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
        Submodule.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨c, trivial, by rw [Algebra.smul_def, mul_comm]⟩
      · rintro ⟨c, -, rfl⟩
        exact ⟨c, by rw [Algebra.smul_def]⟩
    rw [← Module.length_ne_top_iff,
      ← (Submodule.Quotient.restrictScalarsEquiv A I).length_eq, hI]
    let i : B →ₗ[A] L := B.val.toLinearMap
    have hi : Function.Injective i := Subtype.val_injective
    have hlen := (QuotSMulTop.congr x (LinearEquiv.ofInjective i hi)).length_eq.trans_le
      (length_quotient_smul_le_finrank_mul A K (LinearMap.range i) hx)
    exact ne_top_of_le_ne_top
      (WithTop.mul_ne_top (ENat.natCast_ne_top _) (Module.length_ne_top_iff.mpr
        (isFiniteLength_quotient_span_singleton A (mem_nonZeroDivisors_of_ne_zero hx)))) hlen
  have quotientLength (J : Ideal B) (hJ : J ≠ ⊥) : IsFiniteLength A (B ⧸ J) := by
    obtain ⟨x, hx, hxJ⟩ := meetBase J hJ
    have hle : Ideal.span {algebraMap A B x} ≤ J :=
      (Ideal.span_singleton_le_iff_mem J).mpr hxJ
    exact (principalLength hx).of_surjective
      (f := (Ideal.Quotient.factorₐ A hle).toLinearMap) (Ideal.Quotient.factor_surjective hle)
  refine ⟨?_, ?_, quotientLength⟩
  · rw [isNoetherianRing_iff_ideal_fg]
    intro J
    rcases eq_or_ne J ⊥ with rfl | hJ
    · exact Submodule.fg_bot
    obtain ⟨x, hx, hxJ⟩ := meetBase J hJ
    let I : Ideal B := Ideal.span {algebraMap A B x}
    have hle : I ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr hxJ
    apply Submodule.fg_of_fg_map_of_fg_inf_ker I.mkQ
    · exact fg_of_isFiniteLength_subring A (principalLength hx) _
    · rw [Submodule.ker_mkQ, inf_eq_right.mpr hle]
      exact Submodule.fg_span (Set.finite_singleton _)
  · refine ⟨fun {p} hp hpPrime => ?_⟩
    let : p.IsPrime := hpPrime
    let : IsArtinianRing (B ⧸ p) :=
      isArtinian_of_tower A (isFiniteLength_iff_isNoetherian_isArtinian.mp (quotientLength p hp)).2
    exact Ideal.Quotient.maximal_of_isField p (IsArtinianRing.isField_of_isDomain (B ⧸ p))
