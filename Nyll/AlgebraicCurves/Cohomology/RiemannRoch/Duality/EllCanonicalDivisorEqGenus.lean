/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch

/-!
# Ell canonical Divisor eq genus of riemann Roch
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Ell_canonicalDivisor_eq_genus_of_riemannRoch

open AlgebraicCurve KaehlerDifferential

theorem _root_.AlgebraicCurve.ell_canonicalDivisor_eq_genus_of_riemannRoch {K F : Type*} [Field K]
  [Field F] [Algebra K F] [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K
  F, v.DCoordGenerates] (hRR : FunctionFieldRiemannRoch K F) (hC : ConstantsAreBase K F) {ω :
  Ω[F⁄K]} (hω : ω ≠ 0) :
    (ell (canonicalDivisorOf hω) : ℤ) = (genus K F : ℤ) := by
  apply (sub_right_inj (a := (1 : ℤ))).mp
  simpa only [map_zero, zero_add, sub_zero, ell_zero_eq_one_of_constantsAreBase hC, Nat.cast_one]
    using hRR hω (0 : Divisor K F)
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Ell_canonicalDivisor_eq_genus_of_riemannRoch
end ProofImplementation
