/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.GenericFieldSource
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantBaseChange
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantLocalization
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Construction.Transport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointSourceRayInertia
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Closed points and the original boundary after separable constant extension

The original supplied generic source and the literal constant base change
identify every model place with the original place at its projected closed
point. The comparison uses the existing constant embedding and germ equation.
It applies to any separable intermediate constant field in the same ambient
field, without finiteness or closedness assumptions on that ambient field.

The actual pulled-back open complement consequently corresponds to the original
reduced boundary modulus. No new point-place map, curve model, or constant
embedding is introduced here.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open FunctionField FunctionField.RayClass
open AlgebraicGeometry.SmoothProperCurve

namespace EtaleFundamentalGroups.Inertia

attribute [local instance]
  CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
  constantAlgebra constantScalarTower

private theorem model_germ_mem_place
    {C G : Type u} [Field C] [Field G] [Algebra C G]
    (M : CurveModel C G) (y : closedPoints M.C)
    (V : M.C.Opens) [Nonempty V] (hy : y.val ∈ V) (a : Γ(M.C, V)) :
    M.ffEquiv.symm (M.C.germToFunctionField V a) ∈
      (M.placeEquiv y).toValuationSubring := by
  change M.ffEquiv.symm (M.C.germToFunctionField V a) ∈
    (M.placeOfPoint y).toValuationSubring.toSubring
  rw [← M.range_stalk_eq y]
  refine ⟨(M.C.presheaf.germ V y.val hy).hom a, ?_⟩
  change M.ffEquiv.symm
    (algebraMap (M.C.presheaf.stalk y.val) M.C.functionField
      ((M.C.presheaf.germ V y.val hy).hom a)) = _
  rw [Scheme.algebraMap_germ_eq_germToFunctionField]

section SuppliedSource

variable {k F Ω : Type u} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (p : Spec (.of F) ⟶ X) [IsDominant p] [IsPreimmersion p]
    (hp : p ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (C : IntermediateField k Ω) [Algebra.IsSeparable k C]

local notation "G" => IntermediateField.adjoin F (C : Set Ω)
local notation "Y" => (pullback c (specMap k C) : Scheme)

private theorem model_projection_place_restrict
    (M : CurveModel C G) (π : M.C ⟶ X)
    (hπ : ∀ (V : X.Opens) [Nonempty V] [Nonempty (π ⁻¹ᵁ V)] (a : Γ(X, V)),
      M.ffEquiv.symm (M.C.germToFunctionField (π ⁻¹ᵁ V) ((π.app V).hom a)) =
        algebraMap F G (genericFieldSourceRingEquiv p (X.germToFunctionField V a)))
    (y : closedPoints M.C) :
    ∃ x : closedPoints X, x.val = π y.val ∧
      algebraicConstantPlaceRestrict (K := F) C F (M.placeEquiv y) =
        closedPointSourcePlace c p hp x := by
  let W := M.placeEquiv y
  let v := algebraicConstantPlaceRestrict (K := F) C F W
  have hmem (V : X.Opens) [Nonempty V] (hy : π y.val ∈ V) (a : Γ(X, V)) :
      algebraMap F G (genericFieldSourceRingEquiv p (X.germToFunctionField V a)) ∈
        W.toValuationSubring := by
    have : Nonempty (π ⁻¹ᵁ V) := ⟨⟨y.val, hy⟩⟩
    rw [← hπ V a]
    exact model_germ_mem_place M y (π ⁻¹ᵁ V) hy ((π.app V).hom a)
  have hne : π y.val ≠ genericPoint X := by
    intro hη
    apply v.ne_top'
    apply SetLike.ext
    intro f
    constructor
    · intro _
      exact ValuationSubring.mem_top f
    · intro _
      change f ∈ (algebraicConstantPlaceRestrict (K := F) C F W).toValuationSubring
      rw [algebraicConstantPlaceRestrict_toValuationSubring]
      change algebraMap F G f ∈ W.toValuationSubring
      obtain ⟨V, hηV, a, ha⟩ :=
        X.presheaf.exists_germ_eq ((genericFieldSourceRingEquiv p).symm f)
      have : Nonempty V := ⟨⟨genericPoint X, hηV⟩⟩
      have hy : π y.val ∈ V := by
        rw [hη]
        exact hηV
      have hgen : X.germToFunctionField V a =
          (genericFieldSourceRingEquiv p).symm f := ha
      have h := hmem V hy a
      rw [hgen, RingEquiv.apply_symm_apply] at h
      exact h
  let x : closedPoints X := ⟨π y.val, mem_closedPoints_iff.mpr
    (isClosed_singleton_of_ne_genericPoint c (π y.val) hne)⟩
  let : Algebra (X.presheaf.stalk x.val) F := genericFieldSourceStalkAlgebra p x.val
  have hle : (closedPointSourcePlace c p hp x).toValuationSubring ≤
      v.toValuationSubring := by
    intro f hf
    have hfr : f ∈ (algebraMap (X.presheaf.stalk x.val) F).range := by
      rw [closedPointSourcePlace_range c p hp x]
      exact hf
    obtain ⟨a, rfl⟩ := hfr
    obtain ⟨V, hxV, s, hs⟩ := X.presheaf.exists_germ_eq a
    have : Nonempty V := ⟨⟨x.val, hxV⟩⟩
    change algebraMap (X.presheaf.stalk x.val) F a ∈
      (algebraicConstantPlaceRestrict (K := F) C F W).toValuationSubring
    rw [algebraicConstantPlaceRestrict_toValuationSubring]
    change algebraMap F G
      (genericFieldSourceRingEquiv p
        (algebraMap (X.presheaf.stalk x.val) X.functionField a)) ∈ W.toValuationSubring
    rw [← hs, Scheme.algebraMap_germ_eq_germToFunctionField]
    exact hmem V hxV s
  have heq : (closedPointSourcePlace c p hp x).toValuationSubring =
      v.toValuationSubring :=
    ValuationSubring.eq_of_le_of_ne_top _ hle v.ne_top'
  exact ⟨x, rfl, (Place.ext heq).symm⟩

variable [GeometricallyIntegral c] [IsProper c]

/-- In the literal separable constant base change, each closed point gives a
place of the original constant compositum. Restricting that place to the
supplied original field has exactly the projected closed-point center. -/
theorem exists_constantClosedPointPlaceEquiv :
    ∃ e : closedPoints Y ≃ Place C G,
      ∀ z : closedPoints Y,
        ((closedPointSourcePlaceEquiv c p hp).symm
          (algebraicConstantPlaceRestrict (K := F) C F (e z))).val =
            (pullback.fst c (specMap k C)) z.val := by
  obtain ⟨M, _hM, eC, _heC, hcoeff⟩ :=
    exists_constantBaseChangeCurveModel (Ω := Ω) c p hp C
  let ePoints := CurveModel.closedPointsEquivOfIso eC
  refine ⟨ePoints.trans M.placeEquiv, ?_⟩
  intro z
  obtain ⟨x, hx, hplace⟩ := model_projection_place_restrict c p hp C M
    (eC.hom ≫ pullback.fst c (specMap k C)) hcoeff (ePoints z)
  change ((closedPointSourcePlaceEquiv c p hp).symm
    (algebraicConstantPlaceRestrict (K := F) C F (M.placeEquiv (ePoints z)))).val = _
  rw [hplace]
  change ((closedPointSourcePlaceEquiv c p hp).symm
    ((closedPointSourcePlaceEquiv c p hp) x)).val = _
  rw [Equiv.symm_apply_apply, hx, Scheme.Hom.comp_apply]
  exact congrArg (pullback.fst c (specMap k C)) (Scheme.inv_hom_apply eC z.val)

end SuppliedSource

section OriginalOpen

variable {k : Type u} [Field k]
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [GeometricallyIntegral c]
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]

variable (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [Algebra k Ω] (C : IntermediateField k Ω) [Algebra.IsSeparable k C]

local notation "F" => U.functionField
local notation "G" => IntermediateField.adjoin F (C : Set Ω)
local notation "Y" => (pullback c (specMap k C) : Scheme)
local notation "pr" => pullback.fst c (specMap k C)

attribute [local instance]
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion smoothOpenCurve

/-- The complement of the literal base-changed open immersion is exactly the
original boundary modulus under restriction from the same separable constant
compositum. The source field is the original open curve's function field. -/
theorem exists_openSourceConstantBoundaryPlaceEquiv :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [IsScalarTower k U.functionField Ω],
    ∃ e : closedPoints Y ≃ Place C G,
      ∀ z : closedPoints Y,
        openSourceBoundaryModulus c j
          (algebraicConstantPlaceRestrict (K := F) C F (e z)) = 1 ↔
            z.val ∉ Set.range (pullback.snd j pr) := by
  intro baseAlgebra hTower
  let p : Spec (.of F) ⟶ X := U.fromSpecStalk (genericPoint U) ≫ j
  have hp : p ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F)) :=
    (Category.assoc (U.fromSpecStalk (genericPoint U)) j c).trans
      (fromSpecStalk_genericPoint_comp_base (j ≫ c))
  obtain ⟨e, he⟩ := exists_constantClosedPointPlaceEquiv (Ω := Ω) c p hp C
  refine ⟨e, ?_⟩
  intro z
  rw [openSourceBoundaryModulus_eq_one_iff]
  change ((openSourcePlaceEquiv c j).symm
    (algebraicConstantPlaceRestrict (K := F) C F (e z))).val ∉ Set.range j ↔ _
  have hcenter : ((openSourcePlaceEquiv c j).symm
      (algebraicConstantPlaceRestrict (K := F) C F (e z))).val = pr z.val := he z
  rw [hcenter, Scheme.Pullback.range_snd]
  rfl

end OriginalOpen

end EtaleFundamentalGroups.Inertia
