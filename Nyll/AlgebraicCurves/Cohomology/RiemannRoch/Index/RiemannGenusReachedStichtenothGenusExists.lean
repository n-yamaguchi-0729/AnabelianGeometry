/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.FinrankOmegaSpaceEqEllCanonicalSub

/-! # Recovering genus from the paired dimensions at zero and a canonical divisor -/

public section

namespace AlgebraicCurve

theorem riemannGenusReached_of_stichtenothGenusExists {K : Type*} {F :
  Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K F, v.DCoordGenerates] [HasCanonicalLocalResidueKStar K F]
    (hSG : StichtenothGenusExists K F)
    (hWK : WeilKaehlerAgree K F) (hC : ConstantsAreBase K F) :
    RiemannGenusReached K F (genus K F) := by
  obtain ⟨places, finite, γ, D, attained⟩ := hSG
  refine ⟨places, finite, D, ?_⟩
  have existsDiff : ∃ ω : KaehlerDifferential K F, ω ≠ 0 := exists_ne _
  let C := canonicalDivisorOf existsDiff.choose_spec
  have paired (E : Divisor K F) :
      (ell (C - E) : ℤ) = (ell E : ℤ) - (E.degree + 1 - γ) := by
    have dim := finrank_omegaSpace_eq_ell_canonical_sub_of_genusReached attained hWK
      existsDiff.choose_spec E
    rw [finrank_omegaSpace_eq_indexOfSpecialty] at dim
    exact (congrArg Int.ofNat dim.symm).trans (indexOfSpecialty_eq_of_genusReached attained E).2
  have init := paired 0
  have last := paired C
  rw [sub_zero, map_zero, ell_zero_eq_one_of_constantsAreBase hC] at init
  rw [sub_self, ell_zero_eq_one_of_constantsAreBase hC] at last
  have agree : (genus K F : ℤ) = γ := by
    rw [genus, dite_eq_left existsDiff]
    change ((Int.toNat (C.degree + 2) / 2 : ℕ) : ℤ) = γ
    omega
  rwa [agree]

end AlgebraicCurve
