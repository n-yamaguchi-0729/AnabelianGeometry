/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Function-field maps and local rings

The canonical map on function fields commutes with every stalk map, not
only with global sections. For an open immersion it therefore identifies
the actual local-ring subrings. This supplies the local equations needed
when restricting a Kummer construction to an open curve.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- Function-field pullback commutes with taking the generic germ of a
section over any nonempty open, with nonempty inverse image. -/
theorem functionFieldMap_comp_germToFunctionField
    (f : Y ⟶ X) (hf : DenseRange f) (U : X.Opens)
    [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    (f.denseFieldMap hf).comp (X.germToFunctionField U).hom =
      (Y.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom := by
  let : IsDominant f := ⟨hf⟩
  refine RingHom.ext fun a => ?_
  have h := f.functionFieldMap_germToFunctionField (U := U)
    (V := f ⁻¹ᵁ U) le_rfl a
  rw [Scheme.Hom.appLE_eq_app] at h
  exact h

/-- The actual map on function fields commutes with the actual map on
local rings at every point. -/
theorem functionFieldMap_algebraMap_stalk
    (f : Y ⟶ X) (hf : DenseRange f) (y : Y) (a : X.presheaf.stalk (f y)) :
    f.denseFieldMap hf (algebraMap (X.presheaf.stalk (f y)) X.functionField a) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (f.stalkMap y a) := by
  obtain ⟨U, hy, aU, haU⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨y, hy⟩⟩
  rw [← haU, X.algebraMap_germ_eq_germToFunctionField hy aU]
  have hgeneric := congrArg
    (fun q : Γ(X, U) →+* Y.functionField => q aU)
    (f.functionFieldMap_comp_germToFunctionField hf U)
  have hstalk := ConcreteCategory.congr_hom (f.germ_stalkMap U y hy) aU
  change f.stalkMap y (X.presheaf.germ U (f y) hy aU) =
    Y.presheaf.germ (f ⁻¹ᵁ U) y hy (f.app U aU) at hstalk
  rw [hstalk, Y.algebraMap_germ_eq_germToFunctionField hy (f.app U aU)]
  exact hgeneric

/-- An open immersion identifies, inside the identified function fields,
the actual local-ring images at corresponding points. -/
theorem functionFieldMap_mem_stalk_range_iff_of_isOpenImmersion
    (f : Y ⟶ X) [IsOpenImmersion f] (hf : DenseRange f) (y : Y)
    (a : X.functionField) :
    f.denseFieldMap hf a ∈ (algebraMap (Y.presheaf.stalk y) Y.functionField).range ↔
      a ∈ (algebraMap (X.presheaf.stalk (f y)) X.functionField).range := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (f.stalkMap y)).2 b
    refine ⟨c, (f.denseFieldMap hf).injective ?_⟩
    rw [f.functionFieldMap_algebraMap_stalk hf y c, hc]
    exact hb
  · rintro ⟨b, hb⟩
    refine ⟨f.stalkMap y b, ?_⟩
    rw [← f.functionFieldMap_algebraMap_stalk hf y b, hb]

end AlgebraicGeometry.Scheme.Hom
