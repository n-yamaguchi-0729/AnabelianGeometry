/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.WeilCanonicalRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists

/-! # Riemann–Roch in terms of function field genus -/

public section

namespace AlgebraicCurve

universe u v

theorem eq_genusFF_of_forall_ell_sub_ell_eq
    {K : Type u} {F : Type v} [Field K] [PerfectField K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] (hC : ConstantsAreBase K F)
    {Kc : Divisor K F} {g : ℕ}
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g) :
    g = genusFF K F := by
  obtain ⟨W, formula⟩ := exists_weilCanonical_riemannRoch K F hC
  obtain ⟨P⟩ := (stichtenothGenusExists_of_isCurveOver hC).1
  have : Module.Finite K P.ResidueField := IsCurveOver.finiteResidue P
  have positive : 1 ≤ (P.deg : ℤ) := by
    exact_mod_cast (show 1 ≤ P.deg from Module.finrank_pos)
  let n : ℤ := 2 * (g : ℤ) + 2 * genusFF K F
  let D : Divisor K F := Finsupp.single P n
  have large : n ≤ D.degree := by
    unfold D
    rw [Divisor.degree_single]
    exact le_mul_of_one_le_right (by unfold n; omega) positive
  unfold n at large
  have lhs := ell_of_canonical_formula hRR D (by omega)
  have rhs := ell_of_canonical_formula formula D (by omega)
  omega

end AlgebraicCurve
