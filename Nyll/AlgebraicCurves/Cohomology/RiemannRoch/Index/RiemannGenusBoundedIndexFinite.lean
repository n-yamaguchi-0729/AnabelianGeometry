/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Mathlib.Tactic.Linarith

/-! A finite adelic quotient bounds the Riemann genus. -/

@[expose] public section

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.RiemannGenusBoundedIndexFinite

noncomputable section

open _root_.AlgebraicCurve Module
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs
open IndexOfSpecialty_eq_of_genusReached.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem indexOfSpecialty_sub_of_ge [IsCurveOver K F] [Nonempty (Place K F)]
    {D₀ D : Divisor K F} (hD : D₀ ≤ D)
    [FiniteDimensional K (LSpace D)]
    [hfin : Module.Finite K (adeleSpace K F ⧸ adeleBddPrincipal K F D₀)] :
    Module.Finite K (adeleSpace K F ⧸ adeleBddPrincipal K F D) ∧
      (Divisor.degree D - ell D) - (Divisor.degree D₀ - ell D₀)
        = (indexOfSpecialty D₀ : ℤ) - (indexOfSpecialty D : ℤ) := by
  let S := (adeleBdd D₀ ⊔ globalSub K F).comap (adeleSpace K F).subtype
  let T := (adeleBdd D ⊔ globalSub K F).comap (adeleSpace K F).subtype
  have hAB : adeleBdd D₀ ⊔ globalSub K F ≤ adeleBdd D ⊔ globalSub K F :=
    sup_le_sup_right (adeleBdd_mono hD) _
  have hST : S ≤ T := Submodule.comap_mono hAB
  let eS := Submodule.quotEquivOfEq (adeleBddPrincipal K F D₀) S
    (adeleBddPrincipal_eq_comap D₀)
  let eT := Submodule.quotEquivOfEq (adeleBddPrincipal K F D) T
    (adeleBddPrincipal_eq_comap D)
  have : Module.Finite K (adeleSpace K F ⧸ S) := Module.Finite.equiv eS
  have hfactor : Function.Surjective (Submodule.factor hST) := by
    intro y
    obtain ⟨z, rfl⟩ := T.mkQ_surjective y
    exact ⟨S.mkQ z, Submodule.factor_mk hST z⟩
  have hfinT : Module.Finite K (adeleSpace K F ⧸ T) :=
    Module.Finite.of_surjective (Submodule.factor hST) hfactor
  obtain ⟨hfinPiece, hrankPiece⟩ := finrank_adeleBddSup_quotient (K := K) hD
  have := hfinPiece
  have hsum := (AlgebraicCurves.Cohomology.SubmoduleLayers.finrank_quotient_chain
    hAB (adeleBdd_sup_globalSub_le_adeleSpace D)).2
  refine ⟨?_, ?_⟩
  · have := hfinT
    exact Module.Finite.equiv eT.symm
  · have hindexS := (indexOfSpecialty_eq D₀).trans eS.finrank_eq
    have hindexT := (indexOfSpecialty_eq D).trans eT.finrank_eq
    have hcast : (indexOfSpecialty D₀ : ℤ) =
        (indexOfSpecialty D : ℤ) + (finrank K (↥(adeleBdd D ⊔ globalSub K F) ⧸
          (adeleBdd D₀ ⊔ globalSub K F).comap (adeleBdd D ⊔ globalSub K F).subtype) : ℤ) := by
      rw [hindexS, hindexT]
      exact_mod_cast hsum
    rw [← hrankPiece, hcast, add_sub_cancel_left]

theorem degreeSub_ell_le_of_indexFinite [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    {D₀ : Divisor K F}
    (hfin : Module.Finite K (adeleSpace K F ⧸ adeleBddPrincipal K F D₀))
    (D : Divisor K F) :
    Divisor.degree D - ell D ≤ (Divisor.degree D₀ - ell D₀) + indexOfSpecialty D₀ := by
  let E := D ⊔ D₀
  have := hfin
  have : FiniteDimensional K (LSpace E) := _root_.AlgebraicCurve.finiteDimensional_lSpace E
  have hdim := _root_.AlgebraicCurve.ell_sub_ell_le_degree_sub_degree (K := K)
    (show D ≤ E from le_sup_left)
  have hindex := (indexOfSpecialty_sub_of_ge (K := K) (show D₀ ≤ E from le_sup_right)).2
  omega

theorem _root_.AlgebraicCurve.riemannGenusBounded_of_indexFinite {K : Type*} {F : Type*} [Field K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (hfin : IndexOfSpecialtyFinite K F) :
    RiemannGenusBounded K F := by
  obtain ⟨D₀, hD₀⟩ := hfin
  exact ⟨(Divisor.degree D₀ - ell D₀) + indexOfSpecialty D₀,
    degreeSub_ell_le_of_indexFinite hD₀⟩

end

end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.RiemannGenusBoundedIndexFinite
