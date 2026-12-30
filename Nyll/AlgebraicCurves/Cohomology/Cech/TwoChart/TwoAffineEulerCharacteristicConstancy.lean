/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import StacksFrontier.RingTheory.Flat.Prod
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.LocallyConstantFibreEulerChar
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import StacksFrontier.AlgebraicGeometry.BaseAdicFiltration.Basic
public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteToOrderedAffineCoverIff

/-! # Constancy of the two-chart Euler characteristic -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem flat_local_sections
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) [Flat c]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) {U : X.Opens} (aff : IsAffineOpen U) :
    let := moduleSectionsOfHom c M U
    Module.Flat R Γ(M, U) := by
  intro action
  let := algebraOfHom c U
  have : Module.Flat R Γ(X, U) := Stacks.BaseAdicFiltration.flat_sections_of_flat c ⟨U, aff⟩
  have : Module.Invertible Γ(X, U) Γ(M, U) := Scheme.Modules.invertible_affine_sections hM ⟨U, aff⟩
  have : IsScalarTower R Γ(X, U) Γ(M, U) := isScalarTower_sections c M U
  exact Module.Flat.trans R Γ(X, U) Γ(M, U)

/-- The same model gives both the Euler function and the lifting test for sections. -/
theorem flatFiniteCech {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R)) [IsProper c] [Flat c]
    (M : X.Modules) (line : Scheme.Modules.IsInvertible M) :
    let S := 𝒱.sectionsOf c M
    Module.Flat R (S.M0 × S.M1) ∧ Module.Flat R S.M01 ∧
      Module.Finite R S.H0 ∧ Module.Finite R S.H1 := by
  let S := 𝒱.sectionsOf c M
  have : Module.Flat R S.M0 := flat_local_sections c M line 𝒱.isAffineOpen_U0
  have : Module.Flat R S.M1 := flat_local_sections c M line 𝒱.isAffineOpen_U1
  have finite := (OModulePresheaf.cechFinite_toOrderedAffineCover_iff
    (Scheme.Modules.toOModulePresheaf c M) 𝒱).mp
    (OModulePresheaf.cechFinite_ofModules_of_locallyTrivial c M line.exists_trivialization
      𝒱.toOrderedAffineCover)
  exact ⟨Module.Flat.prod, flat_local_sections c M line 𝒱.isAffineOpen_inf, finite.1, finite.2⟩

theorem isLocallyConstant_finrank_ker_sub_finrank_coker_cechDiff_baseChange
    {A : Type u} [CommRing A] [IsNoetherianRing A] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      A))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover) (M : C.Modules) (hM :
      Scheme.Modules.IsInvertible M) :
    IsLocallyConstant fun 𝔭 : PrimeSpectrum A =>
      (Module.finrank 𝔭.asIdeal.ResidueField
          (LinearMap.ker ((𝒱.sectionsOf c M).cechDiff.baseChange 𝔭.asIdeal.ResidueField)) : ℤ) -
        Module.finrank 𝔭.asIdeal.ResidueField
          ((𝔭.asIdeal.ResidueField ⊗[A] (𝒱.sectionsOf c M).M01) ⧸
            LinearMap.range ((𝒱.sectionsOf c M).cechDiff.baseChange 𝔭.asIdeal.ResidueField)) := by
  let S := 𝒱.sectionsOf c M
  obtain ⟨src, dst, cycles, classes⟩ := 𝒱.flatFiniteCech c M hM
  have : Module.Finite A (LinearMap.ker S.cechDiff) := cycles
  have : Module.Finite A (S.M01 ⧸ LinearMap.range S.cechDiff) := classes
  exact TwoChartCech.isLocallyConstant_fibreEulerChar S.cechDiff

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
