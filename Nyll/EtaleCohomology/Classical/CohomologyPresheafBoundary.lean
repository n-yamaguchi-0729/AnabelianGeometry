/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FreeAbelianYoneda
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.ConnectingMapOfMorphism

/-!
# The actual cohomology-presheaf boundary of a short exact sequence

The Ext boundary from quotient sections to degree-one cohomology has
kernel the image of the middle sheaf's sections. For an injective middle
sheaf the boundary is surjective.
-/

@[expose] public section

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits Opposite
open CategoryTheory.Abelian

namespace EtaleCohomology

variable (X : Scheme.{u})
    (S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
    (hS : S.ShortExact)

/-- The actual Ext boundary, written on ordinary sections. -/
def cohomologyPresheafSectionBoundary (V : X.Etale) :
    S.X₃.obj.obj (op V) →+ Sheaf.H'.{u} S.X₁ 1 V where
  toFun s := (Ext.mk₀
    ((freeAbelianSheafYonedaHomEquiv X.smallEtaleTopology V S.X₃).symm s)).comp
      hS.extClass (zero_add 1)
  map_zero' := by
    change (Ext.mk₀
      ((freeAbelianSheafYonedaHomAddEquiv X.smallEtaleTopology V S.X₃).symm 0)).comp _ _ = 0
    rw [map_zero, Ext.mk₀_zero, Ext.zero_comp]
  map_add' s t := by
    change (Ext.mk₀
      ((freeAbelianSheafYonedaHomAddEquiv X.smallEtaleTopology V S.X₃).symm
        (s + t))).comp _ _ = _
    rw [map_add, Ext.mk₀_add, Ext.add_comp]
    rfl

/-- A section has zero boundary precisely when it lifts to the middle sheaf. -/
theorem cohomologyPresheafSectionBoundary_eq_zero_iff
    (V : X.Etale) (s : S.X₃.obj.obj (op V)) :
    cohomologyPresheafSectionBoundary X S hS V s = 0 ↔
      ∃ t, S.g.hom.app (op V) t = s := by
  let P := (freeAbelianSheafYoneda X.smallEtaleTopology).obj V
  let e := freeAbelianSheafYonedaHomEquiv X.smallEtaleTopology V S.X₃
  let a : P ⟶ S.X₃ := e.symm s
  change (Ext.mk₀ a).comp hS.extClass (zero_add 1) = 0 ↔ _
  rw [← hS.exists_comp_mk₀_g_eq_iff_comp_extClass_eq_zero (Ext.mk₀ a)]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨t, rfl⟩ := (Ext.mk₀_bijective P S.X₂).surjective b
    have ht : t ≫ S.g = a :=
      (Ext.mk₀_bijective P S.X₃).injective (by
        simpa only [Ext.mk₀_comp_mk₀] using hb)
    refine ⟨freeAbelianSheafYonedaHomEquiv X.smallEtaleTopology V S.X₂ t, ?_⟩
    rw [← freeAbelianSheafYonedaHomEquiv_postcomp, ht]
    exact e.apply_symm_apply s
  · rintro ⟨t, ht⟩
    let e₂ := freeAbelianSheafYonedaHomEquiv X.smallEtaleTopology V S.X₂
    let b : P ⟶ S.X₂ := e₂.symm t
    have hb : b ≫ S.g = a := by
      apply e.injective
      rw [freeAbelianSheafYonedaHomEquiv_postcomp]
      change S.g.hom.app (op V) (e₂ (e₂.symm t)) = e (e.symm s)
      rw [e₂.apply_symm_apply, e.apply_symm_apply]
      exact ht
    exact ⟨Ext.mk₀ b, (Ext.mk₀_comp_mk₀ b S.g).trans (congrArg Ext.mk₀ hb)⟩

/-- An injective middle sheaf makes the section boundary surjective. -/
theorem cohomologyPresheafSectionBoundary_surjective [Injective S.X₂] (V : X.Etale) :
    Function.Surjective (cohomologyPresheafSectionBoundary X S hS V) := by
  intro a
  let P := (freeAbelianSheafYoneda X.smallEtaleTopology).obj V
  let e := freeAbelianSheafYonedaHomEquiv X.smallEtaleTopology V S.X₃
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ P hS a
    (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective P S.X₃).surjective b
  refine ⟨e f, ?_⟩
  change (Ext.mk₀ (e.symm (e f))).comp hS.extClass (zero_add 1) = a
  rw [e.symm_apply_apply, hf]
  exact hb

end EtaleCohomology
