/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField
public import Nyll.EtaleFundamentalGroups.Inertia.GenericSourceCurveModelPlaces
public import Nyll.EtaleFundamentalGroups.Inertia.CurveModelSourcePlaceComparison
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointSourceRayInertia
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.AlgebraicCurves.Models.Construction.ConstantModelGenericSource
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces

/-!
# Places of the original open-pair model

The original model has the specified generic source of the original open immersion. Its
original generic-morphism theorem therefore identifies its places with the existing
supplied-source places on that same proper curve. The model, its field coordinate, and its
point-place correspondence are retained.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia

namespace AlgebraicCurve

attribute [local instance]
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

/-- The original open-pair model and the actual source-place construction
assign the same place to each original closed point of the compactification. -/
theorem literalOpenPairModel_placeOfPoint
    {k : Type u} [Field k] {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j] (x : closedPoints C) :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let M := literalOpenPairModel c j
    let p : Spec (.of X.functionField) ⟶ C :=
      X.fromSpecStalk (genericPoint X) ≫ j
    let hp : p ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) :=
      (Category.assoc (X.fromSpecStalk (genericPoint X)) j c).trans
        (fromSpecStalk_genericPoint_comp_base (j ≫ c))
    M.placeOfPoint x = closedPointSourcePlace c p hp x := by
  intro originalAlgebra M p hp
  exact @curveModel_placeOfPoint_eq_closedPointSourcePlace k X.functionField
    (inferInstanceAs (Field k)) (inferInstanceAs (Field X.functionField))
    originalAlgebra M p
    (inferInstanceAs (IsDominant p)) (inferInstanceAs (IsPreimmersion p)) hp
    (literalOpenPairModel_generic c j).symm x

/-- The original model and the native source construction have the same
entire closed-point correspondence in the original open function field. -/
theorem literalOpenPairModel_placeEquiv
    {k : Type u} [Field k] {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j] :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (literalOpenPairModel c j).placeEquiv = openSourcePlaceEquiv c j := by
  intro originalAlgebra
  apply Equiv.ext
  exact literalOpenPairModel_placeOfPoint c j

/-- Both descriptions of the boundary use the same original omitted points
and the same field coordinate, hence define the same actual set of places. -/
theorem literalOpenPairModel_openBoundaryPlaces
    {k : Type u} [Field k] {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j] :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (literalOpenPairModel c j).openBoundaryPlaces j = openSourceBoundaryPlaces c j := by
  intro originalAlgebra
  change {v | ((literalOpenPairModel c j).placeEquiv.symm v).val ∉ Set.range j} =
    {v | ((openSourcePlaceEquiv c j).symm v).val ∉ Set.range j}
  exact congrArg
    (fun e : closedPoints C ≃ Place k X.functionField =>
      {v | (e.symm v).val ∉ Set.range j})
    (literalOpenPairModel_placeEquiv c j)

/-- A compactification isomorphism realizing the specified function-field
map induces that same map on the literal generic sources of its open curves. -/
theorem literalOpenPairModel_openIso_genericSource
    {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {C₁ C₂ X₁ X₂ : Scheme.{u}}
    [IsIntegral C₁] [IsIntegral C₂] [IsIntegral X₁] [IsIntegral X₂]
    (c₁ : C₁ ⟶ Spec (.of k₁)) (c₂ : C₂ ⟶ Spec (.of k₂))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (ψ : X₁.functionField ≃+* X₂.functionField) (t : C₁ ≅ C₂) (f : X₁ ≅ X₂)
    (hf : f.hom ≫ j₂ = j₁ ≫ t.hom) :
    let : Algebra k₁ X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let : Algebra k₂ X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    (∀ (hdense : DenseRange t.hom) (z : X₂.functionField),
      t.hom.denseFieldMap hdense ((literalOpenPairModel c₂ j₂).ffEquiv z) =
        (literalOpenPairModel c₁ j₁).ffEquiv (ψ.symm z)) →
      X₁.fromSpecStalk (genericPoint X₁) ≫ f.hom =
        Spec.map (CommRingCat.ofHom ψ.symm.toRingHom) ≫
          X₂.fromSpecStalk (genericPoint X₂) := by
  intro originalAlgebra₁ originalAlgebra₂ hfield
  have hgeneric := CurveModel.genericSource_comp_iso_eq_of_functionFieldMap
    ψ (literalOpenPairModel c₁ j₁) (literalOpenPairModel c₂ j₂) t hfield
  rw [← literalOpenPairModel_generic c₁ j₁,
    ← literalOpenPairModel_generic c₂ j₂] at hgeneric
  change (X₁.fromSpecStalk (genericPoint X₁) ≫ j₁) ≫ t.hom =
    Spec.map (CommRingCat.ofHom ψ.symm.toRingHom) ≫
      X₂.fromSpecStalk (genericPoint X₂) ≫ j₂ at hgeneric
  apply (cancel_mono j₂).mp
  simpa only [Category.assoc, hf] using hgeneric


end AlgebraicCurve
