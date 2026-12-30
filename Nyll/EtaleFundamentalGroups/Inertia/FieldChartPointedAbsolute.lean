module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisPointedSquare
public import Nyll.SchemeTheory.FunctionFields.OpenChartGenericPoints

/-! # Pointed absolute Galois maps in the original function field chart -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Inertia

universe u

private theorem pointed_id_transport_back
    {X : Scheme.{u}} [ConnectedSpace X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x y : Spec (.of Ω) ⟶ X) (h : x = y) (a : π₁ᵉᵗ(x)) (b : π₁ᵉᵗ(y))
    (hb : continuousConjAut (eqToIso (congrArg fiber ((Category.comp_id y).trans h.symm)))
      (fundamentalGroupHom (𝟙 X) y b) = a) :
    pointedFundamentalGroupHom (𝟙 X) x y ((Category.comp_id x).trans h) a = b := by
  subst y
  have he := (pointedGroupMap_eq_conj_of_equal_point (𝟙 X) x x (Category.comp_id x) b).trans hb
  rw [pointedFundamentalGroupHom_id] at he ⊢
  exact he.symm

/-- Transporting the chart point along its literal point equality identifies
all original field-source representatives by scalar restriction. -/
theorem fieldSourceAbsoluteGaloisHom_of_equal_point
    (F L Ω : Type u) [Field F] [Field L] [Field Ω] [IsSepClosed Ω]
    (X : Scheme.{u}) [IsIntegral X] [ConnectedSpace X]
    [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsSepClosure F Ω] [IsSepClosure L Ω]
    (jF : Spec (.of F) ⟶ X) (jL : Spec (.of L) ⟶ X)
    (h : ξ F Ω ≫ jF = ξ L Ω ≫ jL) :
    let t := pointedFundamentalGroupHom (𝟙 X) (ξ F Ω ≫ jF) (ξ L Ω ≫ jL)
      ((Category.comp_id (ξ F Ω ≫ jF)).trans h)
    (t.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom F Ω jF).toMonoidHom).comp
        (AlgEquiv.restrictScalarsHom F) = (fieldSourceAbsoluteGaloisHom L Ω jL).toMonoidHom := by
  intro t
  apply MonoidHom.ext
  intro σ
  have hnat := fieldSourceAbsoluteGaloisHom_naturality F L Ω (𝟙 X)
    jL jF ((Category.comp_id (ξ L Ω ≫ jL)).trans h.symm) σ
  exact pointed_id_transport_back _ _ h _ _ hnat

/-- Transporting the chart point along its literal point equality identifies
all original absolute representatives with those in the native function field. -/
theorem fieldSourceAbsoluteGaloisHom_chart_to_native
    (F Ω : Type u) [Field F] [Field Ω] [IsSepClosed Ω]
    (X : Scheme.{u}) [IsIntegral X] [ConnectedSpace X]
    [Algebra F X.functionField] [Algebra F Ω] [Algebra X.functionField Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosure F Ω] [IsSepClosure X.functionField Ω]
    (j : Spec (.of F) ⟶ X) :
    let x := ξ F Ω ≫ j
    let y := X.genericExtensionMorphism Ω
    ∀ h : x = y,
      let t := pointedFundamentalGroupHom (𝟙 X) x y ((Category.comp_id x).trans h)
      (t.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom F Ω j).toMonoidHom).comp
          (AlgEquiv.restrictScalarsHom F) = absoluteGenericGaloisToFundamentalGroup X Ω := by
  intro x y h t
  exact (fieldSourceAbsoluteGaloisHom_of_equal_point F X.functionField Ω X j
    (X.fromSpecStalk (genericPoint X)) h).trans
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom X Ω).symm

/-- An original subgroup of the same coordinate field gives its exact
image through the named pointed model map. This applies to both inertia
and decomposition at that same normalization prime. -/
theorem fieldSource_absoluteSubgroup_pointed_image_of_same_field
    (F Ω : Type u) [Field F] [Field Ω] [Algebra F Ω]
    [IsSepClosure F Ω] [IsSepClosed Ω]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (jX : Spec (.of F) ⟶ X) (jY : Spec (.of F) ⟶ Y)
    (h : (ξ F Ω ≫ jX) ≫ f = ξ F Ω ≫ jY)
    (D : Subgroup Gal(Ω/F)) :
    ((D.map (fieldSourceAbsoluteGaloisHom F Ω jX).toMonoidHom).map
      (pointedFundamentalGroupHom f (ξ F Ω ≫ jX) (ξ F Ω ≫ jY) h).toMonoidHom) =
        D.map (fieldSourceAbsoluteGaloisHom F Ω jY).toMonoidHom := by
  rw [Subgroup.map_map]
  apply congrArg (fun g => D.map g)
  apply MonoidHom.ext
  intro σ
  have hs : σ.restrictScalars F = σ := by
    apply AlgEquiv.ext
    intro x
    rfl
  have hn := fieldSourceAbsoluteGaloisHom_naturality F F Ω f jX jY h σ
  rw [hs] at hn
  exact (pointedGroupMap_eq_conj_of_equal_point f (ξ F Ω ≫ jX) (ξ F Ω ≫ jY) h
    (fieldSourceAbsoluteGaloisHom F Ω jX σ)).trans hn

/-- The original arithmetic-geometric point square compares actual field
representatives after either choice of their equal displayed points. -/
theorem fieldSourceAbsoluteGaloisHom_transport_restriction
    (F L Ω : Type u) [Field F] [Field L] [Field Ω] [IsSepClosed Ω]
    [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsSepClosure F Ω] [IsSepClosure L Ω]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    (jF : Spec (.of F) ⟶ X) (jL : Spec (.of L) ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (hx : ξ F Ω ≫ jF = x) (hy : ξ L Ω ≫ jL = y) (h : y ≫ f = x) :
    let tF := pointedFundamentalGroupHom (𝟙 X) (ξ F Ω ≫ jF) x
      ((Category.comp_id (ξ F Ω ≫ jF)).trans hx)
    let tL := pointedFundamentalGroupHom (𝟙 Y) (ξ L Ω ≫ jL) y
      ((Category.comp_id (ξ L Ω ≫ jL)).trans hy)
    ((tF.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom F Ω jF).toMonoidHom).comp
        (AlgEquiv.restrictScalarsHom F)) =
      (pointedFundamentalGroupHom f y x h).toMonoidHom.comp
        (tL.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom L Ω jL).toMonoidHom) := by
  subst x
  subst y
  simp only [pointedFundamentalGroupHom_id]
  apply MonoidHom.ext
  intro σ
  exact (fieldSourceAbsoluteGaloisHom_naturality F L Ω f jL jF h σ).symm.trans
    (pointedGroupMap_eq_conj_of_equal_point f (ξ L Ω ≫ jL) (ξ F Ω ≫ jF) h
      (fieldSourceAbsoluteGaloisHom L Ω jL σ)).symm

end EtaleFundamentalGroups.Inertia
