/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.H1Extensions
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.ConnectingMapOfMorphism

/-!
# The zero extension class and splitting

The actual connecting class of a short exact sequence vanishes precisely
when the quotient map has a section. This is the exact-sequence criterion
used to detect trivial degree-one cohomology classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe w v u

namespace EtaleFundamentalGroups.Cohomology

/-- The connecting class is zero exactly when the short exact sequence splits
on its quotient. The section is obtained from the actual Ext exact sequence. -/
theorem extClass_eq_zero_iff_exists_section
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {S : ShortComplex C} (hS : S.ShortExact) :
    hS.extClass = 0 ↔ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  rw [← Ext.mk₀_id_comp hS.extClass,
    ← hS.exists_comp_mk₀_g_eq_iff_comp_extClass_eq_zero (Ext.mk₀ (𝟙 S.X₃))]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective S.X₃ S.X₂).surjective b
    rw [Ext.mk₀_comp_mk₀] at hb
    exact ⟨s, (Ext.mk₀_bijective S.X₃ S.X₃).injective hb⟩
  · rintro ⟨s, hs⟩
    exact ⟨Ext.mk₀ s, (Ext.mk₀_comp_mk₀ s S.g).trans (congrArg Ext.mk₀ hs)⟩

end EtaleFundamentalGroups.Cohomology
