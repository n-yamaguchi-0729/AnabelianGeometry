/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataBaseChange
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart

/-! # The literal geometric model of a rational one-point complement -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve AlgebraicGeometry
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra EtaleFundamentalGroups.Tame
open EtaleFundamentalGroups
open AlgebraicCurves.Geometry.Curves.Proofs.SmoothProperCurve_FiniteMapData_exists_baseChange
open AlgebraicGeometry.SmoothProperCurve

namespace AnabelianGeometry.GeometricFundamentalGroup

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] (c : C ⟶ Spec (.of k)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (i : X ⟶ C) [IsOpenImmersion i]

local notation "β" => Spec.algebraMap k K
local notation "W" => pullback β (i ≫ c)
local notation "Cκ" => pullback c β
local notation "cκ" => pullback.snd c β

/-- The original open chart after base change, with the standard coefficient morphism. -/
def coefficientPullbackOpen : W ⟶ Cκ :=
  coefficientModelMap β c i ≫ (pullbackSymmetry β c).hom

instance coefficientPullbackOpen_isOpenImmersion :
    IsOpenImmersion (coefficientPullbackOpen k K c i) :=
  IsOpenImmersion.comp _ _

omit [IsAlgClosed K] [IsIntegral C] [IsIntegral X] [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] [IsOpenImmersion i] in
/-- The base change of a rational puncture is the whole complement of the geometric open. -/
theorem range_coefficientPullbackOpen_eq_compl_section
    (ε : SchemeHomOver (𝟙 (Spec (.of k))) c)
    (h : Set.range i = (Set.range ε.val)ᶜ) :
    Set.range (coefficientPullbackOpen k K c i) = (Set.range (sectionBaseChange K ε).val)ᶜ := by
  let a := (pullbackSymmetry β c).hom
  have ha : a ≫ pullback.fst c β = pullback.snd β c := pullbackSymmetry_hom_comp_fst β c
  change Set.range (a ∘ coefficientModelMap β c i) = _
  rw [Set.range_comp, range_originalGeometricOpen k K c i, h,
    show Set.range (sectionBaseChange K ε).val =
      (pullback.fst c β) ⁻¹' Set.range ε.val from
        AlgebraicGeometry.SmoothProperCurve.range_sectionBaseChange ε K,
    Set.preimage_compl]
  change a '' ((pullback.snd β c) ⁻¹' (Set.range ε.val)ᶜ) =
    (pullback.fst c β) ⁻¹' (Set.range ε.val)ᶜ
  rw [← ha]
  change a '' (a ⁻¹' ((pullback.fst c β) ⁻¹' (Set.range ε.val)ᶜ)) = _
  have haRange : Set.range a = Set.univ := Set.range_eq_univ.mpr a.homeomorph.surjective
  rw [Set.image_preimage_eq_inter_range, haRange, Set.inter_univ]

/-- The literal geometric open-pair function field has the original geometric genus. -/
theorem geometricGenus_eq_genusFF_coefficientPullbackOpen :
    let j := coefficientPullbackOpen k K c i
    let : Algebra K (W : Scheme).functionField := (baseToFunctionField (j ≫ cκ)).toAlgebra
    geometricGenus k c = genusFF K (W : Scheme).functionField := by
  intro j a
  let : Algebra K (Cκ : Scheme).functionField := (baseToFunctionField cκ).toAlgebra
  let E : (Cκ : Scheme).functionField ≃ₐ[K] (W : Scheme).functionField :=
    { j.functionFieldRingEquivOfIsOpenImmersion with
      commutes' := Scheme.Hom.functionFieldMap_baseToFunctionField cκ j
        j.denseRange_of_isOpenImmersion }
  exact (geometricGenus_eq_genusFF_baseChange k c K).trans (genusFF_eq_of_algEquiv E)

end AnabelianGeometry.GeometricFundamentalGroup
