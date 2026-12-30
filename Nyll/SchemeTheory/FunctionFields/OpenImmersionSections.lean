/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-! # Sections under the function-field map of an open immersion -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

local instance topNonempty {X : Scheme} [Nonempty X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨Classical.choice inferInstance, trivial⟩⟩
local instance imageTopNonempty {X Y : Scheme} [Nonempty X]
    (f : X ⟶ Y) [IsOpenImmersion f] : Nonempty (f ''ᵁ ⊤ : Y.Opens) :=
  ⟨⟨f (Classical.choice inferInstance), Classical.choice inferInstance, trivial, rfl⟩⟩

/-- The literal open-immersion function-field map reads the section carried
back by the literal section isomorphism. -/
theorem functionFieldMap_germToFunctionField_appIso_inv
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsOpenImmersion f] (hf : DenseRange f) (s : Γ(X, ⊤)) :
    f.denseFieldMap hf
      (Y.germToFunctionField (f ''ᵁ ⊤) ((f.appIso ⊤).inv s)) =
        X.germToFunctionField ⊤ s := by
  let U : Y.Opens := f ''ᵁ ⊤
  have hx : genericPoint X ∈ f ⁻¹ᵁ U :=
    ⟨genericPoint X, trivial, rfl⟩
  have hy : genericPoint Y ∈ U := by
    rw [← f.map_genericPoint_of_denseRange hf]
    exact hx
  have hn := f.functionFieldMap_germ hf U hy hx ((f.appIso ⊤).inv s)
  change f.denseFieldMap hf
      (Y.germToFunctionField U ((f.appIso ⊤).inv s)) = _ at hn
  rw [hn]
  have hs := CategoryTheory.ConcreteCategory.congr_hom (f.appIso_inv_app ⊤) s
  rw [CategoryTheory.comp_apply] at hs
  rw [hs]
  exact X.presheaf.germ_res_apply
    (eqToHom (f.preimage_image_eq ⊤)) (genericPoint X) hx s

end AlgebraicGeometry.Scheme.Hom
