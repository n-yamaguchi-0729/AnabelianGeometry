/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.IndexOfSpecialtyEqEllSub
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.WeilDifferentialRankOne

/-! The dimension of Weil differentials is the dimension of the canonical space of sections. -/

@[expose] public section

open AlgebraicCurve KaehlerDifferential
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs.WeilDifferentialRankOne

theorem _root_.AlgebraicCurve.finrank_omegaSpace_eq_ell_canonical_sub_of_genusReached {K : Type*}
  {F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [Nonempty (Place K F)]
  [FiniteDimensional K (LSpace (0 : Divisor K F))] [HasCanonicalDivisor (K := K) (F := F)] [∀ v :
  Place K F, v.DCoordGenerates] [HasCanonicalLocalResidueKStar K F]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    (hWK : WeilKaehlerAgree K F) {ω : Ω[F⁄K]} (hω : ω ≠ 0) (D : Divisor K F) :
    Module.finrank K (omegaSpace (K := K) (F := F) D) = ell (canonicalDivisorOf hω - D) := by
  obtain ⟨hne, hmem, hmax⟩ := hWK hω
  rw [finrank_omegaSpace_eq_indexOfSpecialty]
  exact indexOfSpecialty_eq_ell_sub_of_rankOne_max
    (weilDifferentialRankOne_of_genusReached h) hmem hne hmax D
