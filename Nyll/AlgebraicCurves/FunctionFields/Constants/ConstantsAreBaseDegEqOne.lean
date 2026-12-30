/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseIsRational

/-! # Recovering global constants through a residue field equivalence -/

@[expose] public section

namespace AlgebraicCurve

theorem constantsAreBase_of_residueEquiv {K F : Type*} [Field K] [Field F]
    [Algebra K F] [HasPrincipalDivisors K F] (v : Place K F) (e : K ≃ₐ[K] v.ResidueField) :
    ConstantsAreBase K F := by
  have degree : v.deg = 1 := e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self K)
  apply le_antisymm
  · intro f hf
    have regular : f ∈ v.toValuationSubring := by
      apply v.mem_iff_adicValuation_le_one.mpr
      simpa only [zero_apply, WithZero.exp_zero] using mem_lSpace_iff.mp hf v
    let a : v.toValuationSubring := ⟨f, regular⟩
    let y := IsLocalRing.residue v.toValuationSubring a
    have coeff : algebraMap K v.ResidueField (e.symm y) = y :=
      (e.commutes (e.symm y)).symm.trans (e.apply_symm_apply y)
    exact ⟨e.symm y, (v.global_section_eq_constant (degree.trans_ne one_ne_zero) hf a rfl _
      coeff).symm⟩
  · rintro _ ⟨c, rfl⟩
    exact algebraMap_mem_lSpace_zero c

theorem constantsAreBase_of_deg_eq_one {K F : Type*} [Field K] [Field F]
  [Algebra K F]
    [AlgebraicCurve.HasPrincipalDivisors K F]
    (v₀ : AlgebraicCurve.Place K F) (hdeg : v₀.deg = 1) :
    AlgebraicCurve.ConstantsAreBase K F := by
  have bij : Function.Bijective (algebraMap K v₀.ResidueField) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdeg
  exact constantsAreBase_of_residueEquiv v₀ (AlgEquiv.ofBijective
    (Algebra.ofId K v₀.ResidueField) bij)

end AlgebraicCurve
