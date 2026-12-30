/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction

/-! # Changing the choice of normalized local residues -/

@[expose] public section

namespace AlgebraicCurve

/-- Choosing a family and packaging it as a residue instance give the same
functional by definition. -/
theorem residueTheoremK_iff_all_choices {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K F, v.DCoordGenerates] [Nontrivial Ω[F⁄K]] :
    ResidueTheoremK K F ↔
      ∀ [HasCanonicalLocalResidueKStar K F] [HasPrincipalDivisors K F], ResidueTheorem K F := by
  constructor
  · intro h R _ ω hω f
    exact h (fun v => HasCanonicalLocalResidueKStar.dataKStar v) hω f
  · intro h R _ ω hω f
    let : HasCanonicalLocalResidueKStar K F := ⟨R⟩
    exact h hω f

theorem residueTheorem_of_residueTheoremK
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K F]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : AlgebraicCurve.Place K F, v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (h : AlgebraicCurve.ResidueTheoremK K F) :
    ∀ [AlgebraicCurve.HasPrincipalDivisors K F], AlgebraicCurve.ResidueTheorem K F := by
  intro hd
  exact residueTheoremK_iff_all_choices.mp h

/-- Over algebraically closed constants even the functionals on arbitrary
adeles agree. It suffices to compare the local linear maps on a pole bound
for the individual input, without comparing the data structures. -/
theorem weilOfKaehlerK_independent {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [∀ v : Place K F, v.FiniteResidue]
    [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K F, v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (R S : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) : weilOfKaehlerK R hω = weilOfKaehlerK S hω := by
  apply LinearMap.ext
  intro α
  rw [weilOfKaehlerK_apply, weilOfKaehlerK_apply]
  refine finsum_congr fun v => ?_
  have : Module.Finite K v.ResidueField := Place.FiniteResidue.finite
  have : Algebra.IsIntegral K v.ResidueField := Algebra.IsIntegral.of_finite _ _
  have surj := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := K) (K := v.ResidueField)).surjective
  rw [kaehlerResidueTermKFam_apply, kaehlerResidueTermKFam_apply]
  apply congrArg (Algebra.trace K v.ResidueField)
  obtain ⟨n, bound⟩ := v.exists_mem_poleSubmodule (α.val v * v.differentialCoeff ω)
  exact v.canonicalLocalResidueDataK_agree_on_poleSubmodule_of_surj surj (R v) (S v) n bound

end AlgebraicCurve

open AlgebraicCurve

namespace AlgebraicCurves.Differentials.Residues.Proofs.ResidueTheoremK_of_isAlgClosed
namespace AlgebraicCurve

theorem residueTheoremK_of_residueTheorem_isAlgClosed
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [HasCanonicalLocalResidueKStar K F] [∀ v : Place K F, v.FiniteResidue]
    [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K F, v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (hRT : ∀ [HasPrincipalDivisors K F], ResidueTheorem K F) : ResidueTheoremK K F := by
  intro R _ ω hω f
  rw [weilOfKaehlerK_independent R (fun v => HasCanonicalLocalResidueKStar.dataKStar v) hω]
  exact hRT hω f

end AlgebraicCurve
end AlgebraicCurves.Differentials.Residues.Proofs.ResidueTheoremK_of_isAlgClosed
