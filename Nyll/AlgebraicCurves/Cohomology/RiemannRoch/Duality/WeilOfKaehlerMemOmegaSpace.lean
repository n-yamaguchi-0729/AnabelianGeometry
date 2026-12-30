/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil

/-!
# Weil Of Kaehler mem omega Space of residue Theorem
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.WeilOfKaehlerMemOmegaSpace

open AlgebraicCurve

theorem _root_.AlgebraicCurve.weilOfKaehler_mem_omegaSpace_of_residueTheorem {K F : Type*} [Field
  K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F] [HasCanonicalDivisor (K := K) (F
  := F)] [∀ v : Place K F, v.DCoordGenerates] [Nontrivial Ω[F⁄K]] [HasPrincipalDivisors K F]
    (hRT : ResidueTheorem K F) {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    weilOfKaehler K F hω ∈ omegaSpace (canonicalDivisorOf hω) :=
  by
  change weilOfKaehler K F hω ∈
    ((adeleBdd (canonicalDivisorOf hω)).comap (adeleSpace K F).subtype ⊔
      (globalSub K F).comap (adeleSpace K F).subtype).dualAnnihilator
  rw [Submodule.dualAnnihilator_sup_eq]
  constructor
  · exact (Submodule.mem_dualAnnihilator _).mpr fun _ ha ↦
      weilOfKaehler_vanish_adeleBdd_canonical hω ha
  · apply (Submodule.mem_dualAnnihilator _).mpr
    intro a ha
    obtain ⟨f, hf⟩ := Submodule.mem_comap.mp ha
    have heq : (⟨diagonalHom K F f, diagonal_mem_adeleSpace f⟩ : adeleSpace K F) = a :=
      Subtype.ext hf
    simpa only [heq] using hRT hω f
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.WeilOfKaehlerMemOmegaSpace
end ProofImplementation
