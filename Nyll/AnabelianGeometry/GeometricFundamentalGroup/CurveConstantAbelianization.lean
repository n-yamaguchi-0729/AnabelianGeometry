/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusOriginalBase
public import Nyll.AlgebraicCurves.Models.Ramification.RationalBoundaryConstantExtension
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveFullAbelianization
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.EtaleFundamentalGroups.GeometricFiber.HomotopySequenceMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AlgebraicallyClosedConstantExtension
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback

/-! # Full abelianization under extension of algebraically closed constants -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

/-- The actual projection under extension of algebraically closed constants
identifies the full geometric abelianizations in characteristic zero. -/
theorem injective_abelianizationMap_constantExtension
    (k K : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [IsAlgClosed K] [Algebra k K]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [CompactSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (i : U ⟶ C) [IsOpenImmersion i]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) (i ≫ c)) :
    let a := pullback.snd (Spec.algebraMap k K) (i ≫ c)
    Function.Injective (TopologicalAbelianization.map (fundamentalGroupHom a x)) := by
  intro a
  let b := Spec.algebraMap k K
  let Z := pullback c b
  let Y := pullback b (i ≫ c)
  let p : Z ⟶ C := pullback.fst c b
  let d : Z ⟶ Spec (.of K) := pullback.snd c b
  let J : Y ⟶ pullback b c := coefficientModelMap b c i
  let e : pullback b c ≅ Z := pullbackSymmetry b c
  let j : Y ⟶ Z := J ≫ e.hom
  let _ : GeometricallyIntegral c := geometricallyIntegral_of_isAlgClosed c
  let _ : IsIntegral Z := isIntegral_pullback_Spec_field b
  let _ : IsIntegral Y := originalGeometricOpen_isIntegral k K c i
  let _ : IsOpenImmersion J := originalGeometricOpen_isOpenImmersion k K c i
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (J ≫ e.hom))
  let _ : IsProper d := inferInstanceAs (IsProper (pullback.snd c b))
  let _ : SmoothOfRelativeDimension 1 d :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c b))
  let _ : CompactSpace Y := inferInstance
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _ : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
  let _ : Algebra K (Z : Scheme).functionField := (baseToFunctionField d).toAlgebra
  let M := CurveModel.ofSmoothProperCurve c
  let N := CurveModel.ofSmoothProperCurve d
  let i₀ : U ⟶ M.C := i
  let j₀ : Y ⟶ N.C := j
  let _ : IsOpenImmersion i₀ := inferInstanceAs (IsOpenImmersion i)
  let _ : IsOpenImmersion j₀ := inferInstanceAs (IsOpenImmersion j)
  have hg : genusFF K (Z : Scheme).functionField = genusFF k C.functionField :=
    (geometricGenus_eq_genusFF_baseChange k c K).symm.trans
      (geometricGenus_eq_nativeFunctionField k c)
  have hR : Set.range j = p ⁻¹' Set.range i := by
    have hpr : e.hom ≫ p = pullback.snd b c := pullbackSymmetry_hom_comp_fst b c
    have hJ : Set.range J = (pullback.snd b c) ⁻¹' Set.range i :=
      range_originalGeometricOpen k K c i
    change Set.range ((⇑e.hom) ∘ ⇑J) = _
    rw [Set.range_comp, hJ]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      change (e.hom ≫ p) t ∈ Set.range i
      rw [hpr]
      exact ht
    · intro hz
      obtain ⟨t, rfl⟩ := e.hom.homeomorph.surjective z
      refine ⟨t, ?_, rfl⟩
      change (e.hom ≫ p) t ∈ Set.range i at hz
      rw [hpr] at hz
      exact hz
  let rK := N.placeEquiv.symm.subtypeEquivOfSubtype
    (p := fun z : closedPoints N.C => z.val ∉ Set.range j₀)
  let rk := M.placeEquiv.symm.subtypeEquivOfSubtype
    (p := fun z : closedPoints M.C => z.val ∉ Set.range i₀)
  have hr := Nat.card_congr (rK.trans
    ((closedBoundaryPointsEquiv_of_constantExtension c i j hR).trans rk.symm))
  let _ : GeometricallyIrreducible b :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ b
  let _ : GeometricallyConnected b := GeometricallyIrreducible.geometricallyConnected b
  let _ : GeometricallyConnected a := inferInstanceAs
    (GeometricallyConnected (pullback.snd b (i ≫ c)))
  let _ : UniversallyOpen a := inferInstanceAs (UniversallyOpen (pullback.snd b (i ≫ c)))
  have ha := fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected a x
  exact injective_abelianizationMap_of_curve_type N M j₀ i₀ x (x ≫ a)
    (fundamentalGroupHom a x) ha hg hr

end AnabelianGeometry.GeometricFundamentalGroup
