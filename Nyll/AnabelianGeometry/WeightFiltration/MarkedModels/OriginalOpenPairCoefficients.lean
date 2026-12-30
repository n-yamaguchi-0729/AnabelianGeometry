/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.OriginalOpenPairPlaces
public import Nyll.AlgebraicCurves.Models.FunctionFields.AutomorphismGenericSource
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AlgebraicCurves.Models.ConstantExtension.ModelConstants
public import Nyll.AlgebraicCurves.Models.ConstantExtension.FunctionDescent
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangePlaces

/-! # Coefficient action and Frobenius on a geometric open-pair function field -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.Tame

open CategoryTheory.Limits AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve TopologicalSpace

section OriginalCoefficientFunctionField

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    {C X : Scheme.{u}} [IsIntegral X] (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k κ
local notation "Y" => pullback (Spec.algebraMap k κ) (j ≫ c)
local notation "cbar" => pullback.fst b c
local notation "jbar" => coefficientModelMap b c j
local notation "pC" => pullback.snd b c
local notation "pX" => pullback.snd b (j ≫ c)
local notation "M" => originalGeometricOpenPairModel k κ c j
local notation "e" => originalGeometricOpenPairModelIso k κ c j

omit [IsAlgClosed κ] in
/-- On the literal geometric compactification the model's coefficient
isomorphism is the original coefficient pullback isomorphism. -/
theorem originalGeometricOpenPair_coefficientIso (γ : Gal(κ/k)) :
    (M).coefficientIso c e γ = coefficientBaseChangeIso k κ c γ := by
  apply Iso.ext
  apply pullback.hom_ext
  · have hModel := (M).coefficientIso_base c e (pullbackSymmetry_hom_comp_snd b c) γ
    exact hModel.trans (coefficientBaseChangeIso_hom_fst k κ c γ).symm
  · have hModel := (M).coefficientIso_fst c e γ
    have he : (e).hom ≫ pullback.fst c (specMap k κ) = pC :=
      pullbackSymmetry_hom_comp_fst b c
    have hSnd : ((M).coefficientIso c e γ).hom ≫ pC = pC :=
      (congrArg (fun q => ((M).coefficientIso c e γ).hom ≫ q) he).symm.trans
        (hModel.trans he)
    exact hSnd.trans (coefficientBaseChangeIso_hom_snd k κ c γ).symm

omit [IsAlgClosed κ] in
/-- The actual open inclusion intertwines the two literal coefficient
isomorphisms on the open and proper geometric curves. -/
theorem originalGeometricOpenPair_coefficientIso_open (γ : Gal(κ/k)) :
    (coefficientBaseChangeIso k κ (j ≫ c) γ).hom ≫ jbar =
      jbar ≫ ((M).coefficientIso c e γ).hom := by
  let jκ : (Y : Scheme.{u}) ⟶ pullback b c := jbar
  let θ : pullback b c ≅ pullback b c := coefficientBaseChangeIso k κ c γ
  let θopen : (Y : Scheme.{u}) ≅ Y := coefficientBaseChangeIso k κ (j ≫ c) γ
  have hjFst : jκ ≫ (pullback.fst b c) = pullback.fst b (j ≫ c) :=
    originalGeometricOpen_structure k κ c j
  have hjSnd : jκ ≫ pC = pX ≫ j :=
    originalGeometricOpen_projection k κ c j
  have hθFst : θ.hom ≫ pullback.fst b c =
      pullback.fst b c ≫ Spec.map (CommRingCat.ofHom γ.toRingHom) :=
    coefficientBaseChangeIso_hom_fst k κ c γ
  have hθSnd : θ.hom ≫ pC = pC :=
    coefficientBaseChangeIso_hom_snd k κ c γ
  have hsquare : θopen.hom ≫ jκ = jκ ≫ θ.hom := by
    apply pullback.hom_ext
    · calc
        (θopen.hom ≫ jκ) ≫ pullback.fst b c =
          θopen.hom ≫ pullback.fst b (j ≫ c) := by rw [Category.assoc, hjFst]
        _ = pullback.fst b (j ≫ c) ≫ Spec.map (CommRingCat.ofHom γ.toRingHom) :=
          coefficientBaseChangeIso_hom_fst k κ (j ≫ c) γ
        _ = (jκ ≫ θ.hom) ≫ pullback.fst b c := by
          rw [Category.assoc, hθFst, ← Category.assoc, hjFst]
    · calc
        (θopen.hom ≫ jκ) ≫ pC = θopen.hom ≫ (pX ≫ j) := by
          rw [Category.assoc, hjSnd]
        _ = pX ≫ j := by rw [← Category.assoc, coefficientBaseChangeIso_hom_snd]
        _ = (jκ ≫ θ.hom) ≫ pC := by rw [Category.assoc, hθSnd, hjSnd]
  have hθ : ((M).coefficientIso c e γ : pullback b c ≅ pullback b c) = θ :=
    originalGeometricOpenPair_coefficientIso k κ c j γ
  exact hsquare.trans (congrArg (fun η : pullback b c ≅ pullback b c => jκ ≫ η.hom) hθ.symm)

omit [IsAlgClosed κ] in
/-- The model coefficient action on functions is precisely pullback by
the original coefficient automorphism of the literal geometric open. -/
theorem originalGeometricOpenPair_coefficientFunctionFieldEquiv (γ : Gal(κ/k)) :
    SemilinearAut.toRingAut ((M).constantSemilinearAction c e
        (pullbackSymmetry_hom_comp_snd b c) γ) =
      coefficientBaseChangeFunctionFieldEquiv k κ (j ≫ c) γ := by
  change (M).functionFieldAut ((M).coefficientIso c e γ) = _
  let Uκ : Scheme.{u} := pullback (Spec.algebraMap k κ) (j ≫ c)
  let θ := (M).coefficientIso c e γ
  let θopen : Uκ ≅ Uκ := coefficientBaseChangeIso k κ (j ≫ c) γ
  let ν : Uκ ⟶ (M).C := jbar
  let g := (M).functionFieldAut θ
  let A := coefficientBaseChangeFunctionFieldEquiv k κ (j ≫ c) γ
  have hg := (M).functionFieldAut_genericSource θ
  let xgen : Spec (.of Uκ.functionField) ⟶ Uκ :=
    Uκ.fromSpecStalk (genericPoint Uκ)
  have hGeneric : xgen ≫ ν =
      Spec.map (CommRingCat.ofHom (M).ffEquiv.symm.toRingHom) ≫
        (M).C.fromSpecStalk (genericPoint (M).C) :=
    literalOpenPairModel_generic cbar jbar
  rw [← hGeneric] at hg
  have hopen : θopen.hom ≫ ν = ν ≫ θ.hom :=
    originalGeometricOpenPair_coefficientIso_open k κ c j γ
  have hmodel : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        xgen =
      xgen ≫ θopen.hom := by
    let : IsOpenImmersion ν := inferInstanceAs (IsOpenImmersion jbar)
    apply (cancel_mono ν).mp
    calc
      _ = (xgen ≫ ν) ≫ θ.hom :=
        (Category.assoc _ _ _).trans hg
      _ = xgen ≫ (ν ≫ θ.hom) := Category.assoc xgen ν θ.hom
      _ = xgen ≫ (θopen.hom ≫ ν) :=
        congrArg (fun q : Uκ ⟶ (M).C => xgen ≫ q) hopen.symm
      _ = (xgen ≫ θopen.hom) ≫ ν := (Category.assoc xgen θopen.hom ν).symm
  have hnative : Spec.map (CommRingCat.ofHom A.toRingHom) ≫
        xgen =
      xgen ≫ θopen.hom :=
    Spec_functionFieldMap_fromSpecStalk θopen.hom
      (Scheme.Hom.denseRange_of_isOpenImmersion θopen.hom)
  have hcat : CommRingCat.ofHom g.toRingHom = CommRingCat.ofHom A.toRingHom :=
    Spec.map_injective ((cancel_mono (xgen)).mp
      (hmodel.trans hnative.symm))
  apply RingEquiv.ext
  intro x
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hcat) x

variable [IsIntegral C]

omit [IsAlgClosed κ] in
/-- The original constant-model algebra is the actual function-field
embedding induced by projection from the same literal geometric open. -/
theorem originalGeometricOpenPair_constantModelAlgebra (hdense : DenseRange (pX)) :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let M₀ := literalOpenPairModel c j
    let _ : Algebra X.functionField (Y).functionField := M₀.constantModelAlgebra M e
    algebraMap X.functionField (Y).functionField = (pX).denseFieldMap hdense := by
  intro originalAlgebra M₀ baseAlgebra
  have h := M₀.constantModelAlgebra_genericSource M e
  let Uκ : Scheme.{u} := pullback (Spec.algebraMap k κ) (j ≫ c)
  let ygen : Spec (.of Uκ.functionField) ⟶ Uκ :=
    Uκ.fromSpecStalk (genericPoint Uκ)
  have hGeneric : ygen ≫ jbar =
      Spec.map (CommRingCat.ofHom (M).ffEquiv.symm.toRingHom) ≫
        (M).C.fromSpecStalk (genericPoint (M).C) :=
    literalOpenPairModel_generic cbar jbar
  rw [← literalOpenPairModel_generic c j, ← hGeneric] at h
  have he : (e).hom ≫ pullback.fst c (specMap k κ) = pC :=
    pullbackSymmetry_hom_comp_fst b c
  have he' : (e).hom ≫ pullback.fst M₀.toBase (specMap k κ) = pC := he
  have hproj := h.trans (congrArg (fun q : (M).C ⟶ C => (ygen ≫ jbar) ≫ q) he')
  have hmodel : Spec.map (CommRingCat.ofHom (algebraMap X.functionField (Y).functionField)) ≫
        X.fromSpecStalk (genericPoint X) =
      ygen ≫ pX := by
    apply (cancel_mono j).mp
    calc
      _ = (ygen ≫ jbar) ≫ pC :=
        (Category.assoc _ _ _).trans hproj
      _ = _ := by
        rw [Category.assoc, originalGeometricOpen_projection, ← Category.assoc]
  have hcat : CommRingCat.ofHom (algebraMap X.functionField (Y).functionField) =
      CommRingCat.ofHom ((pX).denseFieldMap hdense) := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    exact hmodel.trans (Spec_functionFieldMap_fromSpecStalk pX hdense).symm
  exact congrArg CommRingCat.Hom.hom hcat

variable [Fintype k] [Algebra.IsAlgebraic k κ]

/-- A function on the original geometric open is fixed by the actual
coefficient Frobenius exactly when it is in the image of the original
open function field under its literal pullback projection. -/
theorem originalGeometricOpenPair_frobenius_fixed_iff
    (hdense : DenseRange (pX)) (x : (Y).functionField) :
    coefficientBaseChangeFunctionFieldEquiv k κ (j ≫ c)
        (FiniteField.frobeniusAlgEquivOfAlgebraic k κ) x = x ↔
      x ∈ Set.range ((pX).denseFieldMap hdense) := by
  let originalAlgebra : Algebra k X.functionField :=
    (baseToFunctionField (j ≫ c)).toAlgebra
  let M₀ := literalOpenPairModel c j
  have : IsCurveOver k X.functionField :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      M₀.toBase M₀.ffEquiv M₀.ffEquiv_algebraMap
  have : IsCurveOver κ (Y).functionField :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      (M).toBase (M).ffEquiv (M).ffEquiv_algebraMap
  have : Algebra.EssFiniteType k X.functionField := by
    let : Algebra k M₀.C.functionField := M₀.functionFieldAlgebra
    exact (Algebra.EssFiniteType.iff_of_algEquiv M₀.ffAlgEquiv).mpr
      (essFiniteType_functionField M₀.toBase)
  have he : (e).hom ≫ pullback.snd M₀.toBase (specMap k κ) = (M).toBase :=
    pullbackSymmetry_hom_comp_snd b c
  have hC : ConstantsAreBase k X.functionField :=
    M₀.constantsAreBase_of_constantModel M e he
  let baseAlgebra : Algebra X.functionField (Y).functionField := M₀.constantModelAlgebra M e
  have h := M₀.constantFrobenius_fixed_iff_mem_original M e he hC x
  rw [SemilinearAut.smul_def] at h
  let γ : Gal(κ/k) := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  have hAction := originalGeometricOpenPair_coefficientFunctionFieldEquiv k κ c j γ
  have hMap : algebraMap X.functionField (Y).functionField = (pX).denseFieldMap hdense :=
    originalGeometricOpenPair_constantModelAlgebra k κ c j hdense
  change (SemilinearAut.toRingAut
    ((M).constantSemilinearAction c e (pullbackSymmetry_hom_comp_snd b c) γ)) x = x ↔
      x ∈ Set.range (algebraMap X.functionField (Y).functionField) at h
  rw [hAction, hMap] at h
  exact h

end OriginalCoefficientFunctionField

end EtaleFundamentalGroups.Tame
