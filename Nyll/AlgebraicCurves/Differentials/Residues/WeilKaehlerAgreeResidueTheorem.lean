/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Kaehler.WeilOfKaehlerNeZeroMaximal
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.WeilOfKaehlerMemOmegaSpace

/-! # The residue theorem characterizes the canonical bound -/

public section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K F, v.DCoordGenerates]

theorem WeilKaehlerAgree.residueTheorem [HasPrincipalDivisors K F]
    (agreement : WeilKaehlerAgree K F) : ResidueTheorem K F := by
  intro ω hω f
  exact omegaSpace_vanishGlobal (agreement hω).2.1 (diagonal_mem_globalSub f)

variable [Nontrivial Ω[F⁄K]] in
theorem weilKaehlerAgree_of_residueTheorem [HasSeparableResidue K F] [Nonempty (Place K F)]
    (hRT : ∀ [HasPrincipalDivisors K F], ResidueTheorem K F) : WeilKaehlerAgree K F := by
  intro _ ω hω
  obtain ⟨nz, maximal⟩ := weilOfKaehler_ne_zero_and_maximal hω
  exact ⟨nz, weilOfKaehler_mem_omegaSpace_of_residueTheorem hRT hω, maximal⟩

end AlgebraicCurve
