/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.EllCanonicalDivisorEqGenus

/-!
# Degree canonical Divisor eq of riemann Roch
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Degree_canonicalDivisor_eq_of_riemannRoch

open AlgebraicCurve KaehlerDifferential

theorem _root_.AlgebraicCurve.degree_canonicalDivisor_eq_of_riemannRoch {K F : Type*} [Field K]
  [Field F] [Algebra K F] [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K
  F, v.DCoordGenerates] (hRR : FunctionFieldRiemannRoch K F) (hC : ConstantsAreBase K F) {ω :
  Ω[F⁄K]} (hω : ω ≠ 0) :
    Divisor.degree (canonicalDivisorOf hω) = 2 * (genus K F : ℤ) - 2 := by
  have hdegree := hRR hω (canonicalDivisorOf hω)
  rw [sub_self, ell_zero_eq_one_of_constantsAreBase hC, Nat.cast_one,
    ell_canonicalDivisor_eq_genus_of_riemannRoch hRR hC hω] at hdegree
  omega
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Degree_canonicalDivisor_eq_of_riemannRoch
end ProofImplementation
