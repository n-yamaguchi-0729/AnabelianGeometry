/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.TwoTermComplexKerMapBaseChangeBijectiveModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.BaseChangeEquiv
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DZeroModulesEqZeroIffUnique
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.SectionsTopEquivH0Modules
import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.CoherentBaseChangeTwoTermComplexProjectiveKer

/-! # Projectivity of global sections from constant rank on residue fibres -/

@[expose] public section

universe u

open CategoryTheory
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

namespace AlgebraicGeometry.OModulePresheaf

theorem projective_H0_and_bijective_kerBaseChangeHom_of_isReduced_of_finrank_eq
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (r : ℕ)
    (hconst : ∀ 𝔭 : PrimeSpectrum R,
      let _ := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj
            M) ⊤
      Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj
            M, ⊤) = r)
    (𝒰 : X.OrderedAffineCover) :
    Module.Projective R ((toOModulePresheaf f M).H0 𝒰) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (TwoChartCech.kerBaseChangeHom ((toOModulePresheaf f M).d 𝒰 0)
          A) := by
  obtain ⟨G, a, b, square, universal⟩ :=
    exists_twoTermComplex_kerMapBaseChange_bijective_ofModules f M htriv 𝒰
  have fibres (p : PrimeSpectrum R) :
      Module.finrank p.asIdeal.ResidueField
        (LinearMap.ker (((toOModulePresheaf f M).d 𝒰 0).baseChange p.asIdeal.ResidueField)) =
          r := by
    let K := p.asIdeal.ResidueField
    let g := Scheme.TwoAffineOpenCover.specMap R K
    let N := (Scheme.Modules.pullback (Limits.pullback.fst f g)).obj M
    let q := Limits.pullback.snd f g
    let _ := Scheme.TwoAffineOpenCover.moduleSectionsOfHom q N ⊤
    obtain ⟨comparison⟩ := (nonempty_cech_baseChange_equiv_of_locallyTrivial f 𝒰 M htriv K).1.1
    exact comparison.symm.finrank_eq.trans
      ((sectionsEquivH0 q N (𝒰.baseChange f K)).symm.finrank_eq.trans (hconst p))
  obtain ⟨proj, bc, _⟩ :=
    TwoChartCech.projective_ker_of_isReduced_of_kerMapBaseChange_bijective
      G a b square universal fibres
  exact ⟨proj, bc⟩

end AlgebraicGeometry.OModulePresheaf
