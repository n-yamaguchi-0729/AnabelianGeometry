/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Regular.FiniteFinrankPolarDifferentialsEq

/-! # Regular forms as the zero pole divisor case -/

@[expose] public section

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve

namespace RegularDifferentialsFinrank

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
  [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K F, v.DCoordGenerates]

theorem smul_mem_regularDifferentials_iff {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) (h : F) :
    h • ω₀ ∈ regularDifferentials K F ↔ h ∈ LSpace (canonicalDivisorOf hω₀) := by
  simpa only [Finset.coe_empty, polarDifferentials_empty, PolarFinrank.polarDivisor_as_sum,
    Finset.sum_empty, add_zero] using
      PolarFinrank.smul_mem_polarDifferentials_iff ∅ hω₀ h

/-- Express regular differentials in a fixed nonzero differential frame. -/
def lSpaceCanonicalEquivRegular {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) :
    LSpace (canonicalDivisorOf hω₀) ≃ₗ[K] regularDifferentials K F :=
  restrictDifferentialFrame hω₀ _ _ (smul_mem_regularDifferentials_iff hω₀)

end RegularDifferentialsFinrank

theorem finite_and_finrank_regularDifferentials_eq_genus {K F : Type*}
  [Field K]
    [Field F] [Algebra K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)] :
    Module.Finite K ↥(AlgebraicCurve.regularDifferentials K F) ∧
      Module.finrank K ↥(AlgebraicCurve.regularDifferentials K F) =
        AlgebraicCurve.genus K F := by
  have h := PolarFinrank.rank_formula (K := K) (F := F) ∅
  have empty : ¬ (∅ : Finset (Place K F)).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr rfl
  rw [Finset.coe_empty, polarDifferentials_empty, ite_eq_right empty] at h
  exact h

end AlgebraicCurve

end
