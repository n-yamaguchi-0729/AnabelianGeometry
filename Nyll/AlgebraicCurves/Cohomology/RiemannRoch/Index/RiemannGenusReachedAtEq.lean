/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Mathlib.Tactic.Linarith.Frontend


/-! # Stability after the Riemann genus is attained -/

@[expose] public section

namespace AlgebraicCurve

theorem RiemannGenusReachedAt.degree_sub_ell_eq_iff
    {K F : Type*} [Field K] [Field F]
    [Algebra K F] [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    (D : Divisor K F) :
    Divisor.degree D - ell D = γ - 1 ↔ indexOfSpecialty D = 0 := by
  have hindex := (indexOfSpecialty_eq_of_genusReached h D).2
  omega

theorem RiemannGenusReachedAt.eq_of_ge
    {K F : Type*} [Field K] [Field F]
    [Algebra K F] [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {D : Divisor K F} (hD : D₀ ≤ D) :
    Divisor.degree D - ell D = γ - 1 := by
  have hglobal : globalSub K F ≤ adeleSpace K F := by
    rintro _ ⟨f, rfl⟩
    exact diagonal_mem_adeleSpace f
  have hspan : adeleBdd D ⊔ globalSub K F = adeleSpace K F := by
    apply le_antisymm
    · exact sup_le adeleBdd_le_adeleSpace hglobal
    · rw [adeleSpace_eq_of_genusReached h]
      exact sup_le_sup_right (adeleBdd_mono hD) _
  have hp : adeleBddPrincipal K F D = ⊤ := by
    apply top_unique
    intro a _
    have ha : (a : Place K F → F) ∈ adeleBdd D ⊔ globalSub K F := hspan.symm ▸ a.property
    obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp ha
    exact Submodule.mem_sup.mpr
      ⟨⟨b, adeleBdd_le_adeleSpace hb⟩, hb, ⟨c, hglobal hc⟩, hc, Subtype.ext he⟩
  apply (h.degree_sub_ell_eq_iff D).mpr
  rw [indexOfSpecialty_eq, hp]
  have : Subsingleton (adeleSpace K F ⧸ (⊤ : Submodule K (adeleSpace K F))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

end AlgebraicCurve
