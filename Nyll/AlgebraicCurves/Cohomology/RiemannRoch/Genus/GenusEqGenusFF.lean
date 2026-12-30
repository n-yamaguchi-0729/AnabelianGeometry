/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.IndexOfSpecialtyEqFinrankH1
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.EllCanonicalDivisorEqGenus
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical

/-!
# Genus eq genus FF
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Genus_eq_genusFF

open AlgebraicCurve KaehlerDifferential

theorem _root_.AlgebraicCurve.genus_eq_genusFF
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : AlgebraicCurve.Place K F, v.DCoordGenerates]
    (hRR : AlgebraicCurve.FunctionFieldRiemannRoch K F) (hWDA : AlgebraicCurve.WeilDualityAdelic K
      F)
    (hC : AlgebraicCurve.ConstantsAreBase K F) :
    AlgebraicCurve.genus K F = AlgebraicCurve.genusFF K F := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄K])
  apply Int.ofNat.inj
  calc
    (genus K F : ℤ) = (ell (canonicalDivisorOf hω) : ℤ) :=
      (ell_canonicalDivisor_eq_genus_of_riemannRoch hRR hC hω).symm
    _ = (indexOfSpecialty (0 : Divisor K F) : ℤ) := by
      simpa only [sub_zero] using (hWDA hω (0 : Divisor K F)).symm
    _ = (genusFF K F : ℤ) :=
      congrArg Int.ofNat (indexOfSpecialty_eq_finrank_H1 (0 : Divisor K F))
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Genus_eq_genusFF
end ProofImplementation
