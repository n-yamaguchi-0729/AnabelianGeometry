/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Naturality of the actual generic point

The canonical function-field map commutes with the maps from the generic
stalk spectra. This is used when comparing the actual Kummer characters
on an open curve with geometric pullback from its compactification.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace EtaleFundamentalGroups

universe u

/-- The canonical function-field map is compatible with the original
generic-point morphisms of schemes. -/
theorem Spec_functionFieldMap_fromSpecStalk
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (hf : DenseRange f) :
    Spec.map (CommRingCat.ofHom (f.denseFieldMap hf)) ≫
        X.fromSpecStalk (genericPoint X) =
      Y.fromSpecStalk (genericPoint Y) ≫ f := by
  have : IsDominant f := ⟨hf⟩
  exact AlgebraicGeometry.functionFieldMap_fromSpecStalk f

/-- Composition of the literal function-field maps, detected at the
actual generic-point morphism. -/
theorem functionFieldMap_comp_of_dense
    {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : Y ⟶ X) (hf : DenseRange f) (g : Z ⟶ Y) (hg : DenseRange g) :
    let hgf : DenseRange (g ≫ f) := hf.comp hg f.continuous
    (g.denseFieldMap hg).comp (f.denseFieldMap hf) =
      (g ≫ f).denseFieldMap hgf := by
  intro hgf
  have h : CommRingCat.ofHom ((g.denseFieldMap hg).comp (f.denseFieldMap hf)) =
      CommRingCat.ofHom ((g ≫ f).denseFieldMap hgf) := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    change Spec.map (CommRingCat.ofHom (f.denseFieldMap hf) ≫
      CommRingCat.ofHom (g.denseFieldMap hg)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, Spec_functionFieldMap_fromSpecStalk f hf,
      ← Category.assoc, Spec_functionFieldMap_fromSpecStalk g hg,
      Category.assoc, Spec_functionFieldMap_fromSpecStalk (g ≫ f) hgf]
  exact congrArg CommRingCat.Hom.hom h

end EtaleFundamentalGroups
