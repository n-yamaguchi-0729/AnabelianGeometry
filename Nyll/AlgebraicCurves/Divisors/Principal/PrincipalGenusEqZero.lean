/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Principal.MemPrincipalEllPosAdd
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosedTranscendental

/-! # Degree-zero divisors in genus zero -/

@[expose] public section

open AlgebraicCurve KaehlerDifferential

namespace AlgebraicCurves.Divisors.Proofs.Divisor_isPrincipal_of_genus_eq_zero

theorem AlgebraicCurve.GenusZeroPrincipal.eq_zero_of_nonneg_of_degree_eq_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F] [∀ v : Place K F, v.FiniteResidue]
    {E : Divisor K F} (hE : 0 ≤ E) (hdeg : Divisor.degree E = 0) : E = 0 :=
  Divisor.effective_zero hE hdeg

end AlgebraicCurves.Divisors.Proofs.Divisor_isPrincipal_of_genus_eq_zero

namespace AlgebraicCurve.Divisor

theorem isPrincipal_of_genus_eq_zero
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    (h0 : genus K F = 0) {D : Divisor K F} (hD : Divisor.degree D = 0) :
    Divisor.IsPrincipal D := by
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨ω, nz⟩ := exists_ne (0 : Ω[F⁄K])
  have index := riemannRoch_of_essFiniteType (K := K) (F := F) nz D
  rw [h0, hD] at index
  exact mem_principal.mp (principal_of_section hD (by omega))

end AlgebraicCurve.Divisor
