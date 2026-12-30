/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Nyll.AlgebraicCurves.Differentials.Kaehler.FunctionField

/-! # Cohomology of a rational presentation of a module -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicCurve

theorem placesOf_inf {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (.of K))
    [IsIntegral X] [IsSeparated x] [SmoothOfRelativeDimension 1 x] (U V : X.Opens) :
    let _ := (baseToFunctionField x).toAlgebra
    placesOf x (U ⊓ V) = placesOf x U ∩ placesOf x V := by
  intro alg
  have unique (v : Place K X.functionField) : (placeCentres x v).Subsingleton :=
    by
      intro a ha b hb
      exact eq_of_range_stalk_eq x a b (ha.2.trans hb.2.symm)
  refine Set.Subset.antisymm
    (Set.subset_inter (placesOf_mono x inf_le_left) (placesOf_mono x inf_le_right)) ?_
  rintro v ⟨⟨a, ha, va⟩, ⟨b, hb, vb⟩⟩
  exact ⟨a, ⟨ha, (unique v va vb).symm ▸ hb⟩, va⟩

private noncomputable def identify {K F M : Type u} [Field K] [Field F] [Algebra K F]
    [AddCommGroup M] [Module K M] (p : M →ₗ[K] F) (inj : Function.Injective p)
    (W : Submodule K F) (image : Set.range p = (W : Set F)) : M ≃ₗ[K] W :=
  (LinearEquiv.ofInjective p inj).trans (LinearEquiv.ofEq _ _ (SetLike.coe_injective image))

/-- A chart presentation transports cycles and gives the map on quotient representatives. -/
theorem sectionsComparison
    {K : Type u} [Field K] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (x : X ⟶ Spec
      (CommRingCat.of K))
    [IsIntegral X] [IsSeparated x] [SmoothOfRelativeDimension 1 x]
    (h0 : Nonempty 𝒱.U0) (h1 : Nonempty 𝒱.U1) (M : X.Modules)
    (D : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      AlgebraicCurve.Divisor K X.functionField)
    (φ : ∀ U : X.Opens, Γ(M, U) →+ (X.functionField : Type u))
    (hnat : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ(M, U), φ V (M.presheaf.map (homOfLE h).op m) = φ U m)
    (hsmul : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(M, U)),
      φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m)
    (hinj : ∀ U : X.Opens, Nonempty U → Function.Injective (φ U))
    (hrange : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D : Set
          X.functionField)) :
    let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    Nonempty ((𝒱.sectionsOf x M).H0 ≃ₗ[K]
        ↥(AlgebraicCurve.cechH0 (AlgebraicCurve.placesOf x 𝒱.U0) (AlgebraicCurve.placesOf x 𝒱.U1)
          D)) ∧
      ∃ e : (𝒱.sectionsOf x M).H1 ≃ₗ[K] cechH1 (placesOf x 𝒱.U0) (placesOf x 𝒱.U1) D,
        ∀ s : (𝒱.sectionsOf x M).M01, ∃ hs : φ (𝒱.U0 ⊓ 𝒱.U1) s ∈
            lSpaceOn (placesOf x 𝒱.U0 ∩ placesOf x 𝒱.U1) D,
          e (Submodule.Quotient.mk s) = Submodule.Quotient.mk ⟨φ (𝒱.U0 ⊓ 𝒱.U1) s, hs⟩ := by
  intro alg
  let W := 𝒱.U0 ⊓ 𝒱.U1
  have overlap : Nonempty W := (nonempty_preirreducible_inter 𝒱.U0.isOpen 𝒱.U1.isOpen
    (Set.nonempty_coe_sort.mp h0) (Set.nonempty_coe_sort.mp h1)).to_subtype
  let chart (U : X.Opens) [Nonempty U] :
      let _ := Scheme.TwoAffineOpenCover.moduleSectionsOfHom x M U
      Γ(M, U) →ₗ[K] X.functionField := by
    intro modU
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom x U
    have : IsScalarTower K Γ(X, U) X.functionField := sectionTower x U
    have : IsScalarTower K Γ(X, U) Γ(M, U) :=
      Scheme.TwoAffineOpenCover.isScalarTower_sections x M U
    let L : Γ(M, U) →ₗ[Γ(X, U)] X.functionField :=
      { toFun := φ U
        map_add' := map_add _
        map_smul' := fun a m => (hsmul U a m).trans (Algebra.smul_def a _).symm }
    exact L.restrictScalars K
  let _ := Scheme.TwoAffineOpenCover.moduleSectionsOfHom x M 𝒱.U0
  let _ := Scheme.TwoAffineOpenCover.moduleSectionsOfHom x M 𝒱.U1
  let _ := Scheme.TwoAffineOpenCover.moduleSectionsOfHom x M W
  let E := (identify (chart 𝒱.U0) (hinj _ h0) (lSpaceOn (placesOf x 𝒱.U0) D)
      (hrange _ 𝒱.isAffineOpen_U0 h0)).prodCongr
    (identify (chart 𝒱.U1) (hinj _ h1) (lSpaceOn (placesOf x 𝒱.U1) D)
      (hrange _ 𝒱.isAffineOpen_U1 h1))
  let F := identify (chart W) (hinj W overlap) (lSpaceOn (placesOf x 𝒱.U0 ∩ placesOf x 𝒱.U1) D)
    (by rw [← placesOf_inf]; exact hrange _ 𝒱.isAffineOpen_inf overlap)
  let d := (𝒱.sectionsOf x M).cechDiff
  let δ := cechDiff (placesOf x 𝒱.U0) (placesOf x 𝒱.U1) D
  have square : F.toLinearMap ∘ₗ d = δ ∘ₗ E.toLinearMap := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change φ W ((𝒱.sectionsOf x M).cechDiff p) =
      (cechDiff (placesOf x 𝒱.U0) (placesOf x 𝒱.U1) D (E p) : X.functionField)
    erw [coe_cechDiff_apply, TwoChartCech.Sections.cechDiff_apply, map_sub]
    exact congrArg₂ (· - ·) (hnat 𝒱.U1 W inf_le_right overlap p.2)
      (hnat 𝒱.U0 W inf_le_left overlap p.1)
  have cycles : (LinearMap.ker d).map E.toLinearMap = LinearMap.ker δ := by
    erw [← LinearEquiv.ker_comp F, square, LinearMap.ker_comp,
      Submodule.map_comap_eq_of_surjective E.surjective]
  have image : (LinearMap.range d).map F.toLinearMap = LinearMap.range δ := by
    erw [← LinearMap.range_comp, square, LinearEquiv.range_comp]
  exact ⟨⟨E.ofSubmodules _ _ cycles⟩, Submodule.Quotient.equiv _ _ F image,
    fun s => ⟨(F s).property, rfl⟩⟩

theorem nonempty_linearEquiv_cechH0_and_cechH1_sectionsOf_of_range_eq_lSpaceOn
    {K : Type u} [Field K] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (x : X ⟶ Spec
      (CommRingCat.of K))
    [IsIntegral X] [IsSeparated x] [SmoothOfRelativeDimension 1 x]
    (h0 : Nonempty 𝒱.U0) (h1 : Nonempty 𝒱.U1) (M : X.Modules)
    (D : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      AlgebraicCurve.Divisor K X.functionField)
    (φ : ∀ U : X.Opens, Γ(M, U) →+ (X.functionField : Type u))
    (hnat : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ(M, U), φ V (M.presheaf.map (homOfLE h).op m) = φ U m)
    (hsmul : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(M, U)),
      φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m)
    (hinj : ∀ U : X.Opens, Nonempty U → Function.Injective (φ U))
    (hrange : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D : Set
          X.functionField)) :
    let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    Nonempty ((𝒱.sectionsOf x M).H0 ≃ₗ[K]
        ↥(AlgebraicCurve.cechH0 (AlgebraicCurve.placesOf x 𝒱.U0) (AlgebraicCurve.placesOf x 𝒱.U1)
          D)) ∧
      Nonempty ((𝒱.sectionsOf x M).H1 ≃ₗ[K]
        AlgebraicCurve.cechH1 (AlgebraicCurve.placesOf x 𝒱.U0)
          (AlgebraicCurve.placesOf x 𝒱.U1) D) := by
  intro alg
  obtain ⟨a, b, _⟩ := sectionsComparison 𝒱 x h0 h1 M D φ hnat hsmul hinj hrange
  exact ⟨a, ⟨b⟩⟩

end AlgebraicCurve
