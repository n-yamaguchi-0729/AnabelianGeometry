/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.ExtensionClassesBaerSum

/-!
# Pulling an extension back with its original coefficient identification

The middle object is the actual categorical pullback. Its kernel is identified
using a specified isomorphism to the original kernel, and its short exactness
follows by transporting the Stacks pullback extension along that isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace EtaleFundamentalGroups.Cohomology

variable {C : Type u} [Category.{v} C] [Abelian C]
  (S : ShortComplex C) {F Y : C} (e : F ≅ S.X₁) (f : Y ⟶ S.X₃)

/-- The actual pullback extension, keeping the chosen coefficient object. -/
abbrev coefficientPullbackExtension : ShortComplex C :=
  ShortComplex.mk
    (e.hom ≫ pullback.lift S.f 0 (S.zero.trans (zero_comp).symm))
    (pullback.snd S.g f) (by rw [Category.assoc, pullback.lift_snd, comp_zero])

/-- Its middle map to the original extension preserves the original inclusion. -/
theorem coefficientPullbackExtension_f_fst :
    (coefficientPullbackExtension S e f).f ≫ pullback.fst S.g f = e.hom ≫ S.f := by
  change (e.hom ≫ pullback.lift S.f 0 _) ≫ pullback.fst S.g f = _
  rw [Category.assoc, pullback.lift_fst]

/-- Pullback preserves short exactness, including the original coefficient
identification; no new exactness hypothesis is imposed on the pullback. -/
theorem coefficientPullbackExtension_shortExact (hS : S.ShortExact) :
    (coefficientPullbackExtension S e f).ShortExact := by
  let E : CategoryTheory.Abelian.Extension S.X₃ S.X₁ := ⟨S.X₂, S.f, S.g, S.zero, hS⟩
  let P := E.pullback f
  refine ShortComplex.shortExact_of_iso ?_ P.shortExact
  refine ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) ?_ ?_
  · change e.inv ≫ e.hom ≫ P.f = P.f ≫ 𝟙 _
    rw [e.inv_hom_id_assoc, Category.comp_id]
  · change 𝟙 _ ≫ P.g = P.g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end EtaleFundamentalGroups.Cohomology
