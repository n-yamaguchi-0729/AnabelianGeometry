module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.FieldChartPointedAbsolute

/-! # Restricting the original native point to a specified target chart -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Inertia

universe u

/-- The target coordinate and the original native source agree pointwise
after restriction at a specified map of their original points. -/
theorem fieldSourceAbsoluteGaloisHom_chart_to_native_through_pointed
    (F Ω : Type u) [Field F] [Field Ω] [IsSepClosed Ω]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [Algebra F Y.functionField] [Algebra F Ω] [Algebra Y.functionField Ω]
    [IsScalarTower F Y.functionField Ω]
    [IsSepClosure F Ω] [IsSepClosure Y.functionField Ω]
    (f : Y ⟶ X) (j : Spec (.of F) ⟶ X)
    (x : Spec (.of Ω) ⟶ X) (hx : ξ F Ω ≫ j = x)
    (hf : Y.genericExtensionMorphism Ω ≫ f = x) :
    let t := pointedFundamentalGroupHom (𝟙 X) (ξ F Ω ≫ j) x
      ((Category.comp_id (ξ F Ω ≫ j)).trans hx)
    ((t.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom F Ω j).toMonoidHom).comp
      (AlgEquiv.restrictScalarsHom F)) =
      (pointedFundamentalGroupHom f (Y.genericExtensionMorphism Ω) x hf).toMonoidHom.comp
        (absoluteGenericGaloisToFundamentalGroup Y Ω) := by
  intro t
  let y := Y.genericExtensionMorphism Ω
  let m := (pointedFundamentalGroupHom f y x hf).toMonoidHom
  let jY := Y.fromSpecStalk (genericPoint Y)
  have hn := fieldSourceAbsoluteGaloisHom_transport_restriction
    F Y.functionField Ω f j jY x y hx rfl hf
  change _ = m.comp ((pointedFundamentalGroupHom (𝟙 Y) y y
    (Category.comp_id y)).toMonoidHom.comp
      (fieldSourceAbsoluteGaloisHom Y.functionField Ω jY).toMonoidHom) at hn
  rw [pointedFundamentalGroupHom_id] at hn
  exact hn.trans (congrArg
    (fun a : Gal(Ω/Y.functionField) →* π₁ᵉᵗ(y) => m.comp a)
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom Y Ω).symm)

/-- Repointing the original target to its native generic point and back
identifies the resulting map with the original geometric inclusion. -/
theorem pointedFundamentalGroupHom_transport_target_back
    {X Y : Scheme.{u}} [ConnectedSpace X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : Y ⟶ X) (y : Spec (.of Ω) ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (h : y ≫ f = x) (a : π₁ᵉᵗ(y)) :
    pointedFundamentalGroupHom (𝟙 X) x (y ≫ f)
      ((Category.comp_id x).trans h.symm) (pointedFundamentalGroupHom f y x h a) =
      fundamentalGroupHom f y a := by
  subst x
  rw [pointedFundamentalGroupHom_id]
  rfl

end EtaleFundamentalGroups.Inertia
