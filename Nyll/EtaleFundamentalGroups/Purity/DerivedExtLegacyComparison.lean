/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! # Vanishing of the linear Ext modules used by local cohomology

The module in the local cohomology diagram now has derived Ext as its underlying type.
The degree-specific lemmas retain the existing interface for callers.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

namespace EtaleFundamentalGroups

universe u v

theorem legacyExt_isZero_of_subsingleton_derivedExt
    {R : Type u} [CommRing R] [Small.{v} R]
    (X Y : ModuleCat.{v} R) (i : ℕ)
    (hExt : Subsingleton (Abelian.Ext.{v} X Y i)) :
    IsZero (((Abelian.linearExtFunctor R (ModuleCat.{v} R) i).obj (op X)).obj Y) := by
  let := hExt
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (Abelian.Ext.{v} X Y i))

theorem legacyExt_isZero_of_subsingleton_derivedExt_zero
    {R : Type u} [CommRing R] [Small.{v} R]
    (X Y : ModuleCat.{v} R)
    (hExt : Subsingleton (Abelian.Ext.{v} X Y 0)) :
    IsZero (((Abelian.linearExtFunctor R (ModuleCat.{v} R) 0).obj (op X)).obj Y) :=
  legacyExt_isZero_of_subsingleton_derivedExt X Y 0 hExt

theorem legacyExt_isZero_of_subsingleton_derivedExt_succ
    {R : Type u} [CommRing R] [Small.{v} R]
    (X Y : ModuleCat.{v} R) (n : ℕ)
    (hExt : Subsingleton (Abelian.Ext.{v} X Y (n + 1))) :
    IsZero (((Abelian.linearExtFunctor R (ModuleCat.{v} R) (n + 1)).obj (op X)).obj Y) :=
  legacyExt_isZero_of_subsingleton_derivedExt X Y (n + 1) hExt

end EtaleFundamentalGroups

end
