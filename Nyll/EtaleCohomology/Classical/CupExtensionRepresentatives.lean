/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantCoefficientUnit
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic.ExtOneAndVanishing

/-!
# Actual short extensions representing original degree-one cohomology

Every degree-one class is represented by an actual short exact sequence
of the original module sheaves. The surjectivity statement of Stacks 06XV
provides the representative, and the constant-source comparison identifies
its class with the given cohomology class.
-/

@[expose] public section

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Limits Abelian

namespace EtaleCohomology

section ShortExtensions

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every degree-one Ext class in an abelian category with enough
injectives is represented by an actual short exact sequence. The source
is arbitrary, so the same construction also applies to covering objects. -/
theorem ext_one_exists_shortExact
    [HasExt.{w} C] [EnoughInjectives C] {X Y : C} (a : Ext.{w} X Y 1) :
    ∃ (E : C) (i : Y ⟶ E) (p : E ⟶ X) (h : i ≫ p = 0)
      (hS : (ShortComplex.mk i p h).ShortExact), hS.extClass = a :=
  (Ext.extClass_surjective_and_eq_iff_iso_and_baerSum.{w} C X Y).1 a

end ShortExtensions

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- Every original module Ext class in degree one is the extension
class of an actual short exact sequence in the same module-sheaf category. -/
theorem etaleModuleExt_one_exists_shortExact
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} (a : Ext.{u} F G 1) :
    ∃ (E : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
      (i : G ⟶ E) (p : E ⟶ F) (h : i ≫ p = 0)
      (hS : (ShortComplex.mk i p h).ShortExact), hS.extClass = a :=
  ext_one_exists_shortExact a

end EtaleCohomology
