/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Semilinear.InertiaDegSmul
public import Nyll.AlgebraicCurves.Divisors.Semilinear.RamificationIndexSmul

/-! # Interchanging the legs of a correspondence under semilinear transport -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

theorem pull_square {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] {g : SemilinearAut K F} {h : SemilinearAut K L}
    {i j : F →ₐ[K] L} (hi : i.toRingHom.IsIntegral) (hj : j.toRingHom.IsIntegral)
    (square : ∀ x, h • i x = j (g • x))
    [HasPrincipalDivisors K L] (D : Divisor K F) :
    Divisor.pullbackAlong j hj (g • D) = h • Divisor.pullbackAlong i hi D := by
  refine Finsupp.ext fun u => ?_
  obtain ⟨w, rfl⟩ := MulAction.surjective h u
  have ram : (h • w).ramificationIndexAlong j = w.ramificationIndexAlong i :=
    congrArg sInf (positiveOrders_square (i := i.toRingHom) (j := j.toRingHom)
      (g := g) (h := h) square w)
  rw [divisor_smul_apply_smul, Divisor.pullbackAlong_apply, Divisor.pullbackAlong_apply, ram,
    restriction_square hi hj square w, divisor_smul_apply_smul]

theorem push_square {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] {g : SemilinearAut K F} {h : SemilinearAut K L}
    {i j : F →ₐ[K] L} (hi : i.toRingHom.IsIntegral) (hj : j.toRingHom.IsIntegral)
    (square : ∀ x, h • i x = j (g • x)) (D : Divisor K L) :
    Divisor.pushforwardAlong j hj (h • D) = g • Divisor.pushforwardAlong i hi D := by
  induction D using Finsupp.induction with
  | zero => rw [smul_zero, map_zero, map_zero, smul_zero]
  | single_add w n D _ _ ih =>
    rw [smul_add, map_add, ih, map_add, smul_add, smul_single,
      Divisor.pushforwardAlong_single, Divisor.pushforwardAlong_single,
      restriction_square hi hj square w, inertia_square hi hj square w, smul_single]

theorem pic0_correspondence_swap_smul {K F F' : Type*} [Field K]
    [Field F] [Field F'] [Algebra K F] [Algebra K F'] {g : SemilinearAut K F}
    {g' : SemilinearAut K F'} [HasPrincipalDivisors K F'] (φ ψ : F →ₐ[K] F')
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hFIφ : FundamentalIdentityAlong K φ hφ) (hfinψ : FiniteAlong K ψ)
    (hNψ : NormFormulaAlong K ψ hfinψ)
    (hFIψ : FundamentalIdentityAlong K ψ hψ) (hfinφ : FiniteAlong K φ)
    (hNφ : NormFormulaAlong K φ hfinφ)
    (h₁ : ∀ x : F, g' • (φ x) = ψ (g • x)) (h₂ : ∀ x : F, g' • (ψ x) = φ (g • x))
    (c : Pic0 K F) :
    Pic0.correspondence φ ψ hφ hψ hFIφ hfinψ hNψ (g • c)
      = g • Pic0.correspondence ψ φ hψ hφ hFIψ hfinφ hNφ c := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective c
  have transfer :
      Divisor.correspondence φ ψ hφ hψ (g • (D : Divisor K F)) =
        g • Divisor.correspondence ψ φ hψ hφ (D : Divisor K F) := by
    rw [Divisor.correspondence_apply, Divisor.correspondence_apply,
      pull_square (g := g) (h := g') hψ hφ h₂, push_square (g := g) (h := g') hφ hψ h₁]
  exact congrArg Pic0.mk (show Pic0.degZeroCorrespondence φ ψ hφ hψ hFIφ (degZeroSMulHom g D) =
    degZeroSMulHom g (Pic0.degZeroCorrespondence ψ φ hψ hφ hFIψ D) from Subtype.ext transfer)

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pic0_correspondence_swap_smul

alias solution := AlgebraicCurve.SemilinearAut.pic0_correspondence_swap_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pic0_correspondence_swap_smul
