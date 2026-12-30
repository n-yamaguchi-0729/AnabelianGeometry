/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import StacksFrontier.CategoryTheory.Sites.Modules.UnitsSheaf

/-! # The structure sheaf and its units on the big fppf site -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace FppfRepresentableGroupSchemeSheaf

/-- Ring maps to global sections are represented by affine schemes. -/
def fppfFunctions : Sheaf Scheme.fppfTopology.{u} CommRingCat.{u} := by
  refine ⟨Scheme.Γ, fun A => ?_⟩
  let h : (Scheme.Γ ⋙ coyoneda.obj (Opposite.op A)).RepresentableBy (Spec A) :=
    { homEquiv {X} := (Quiver.Hom.opEquiv.trans
        (ΓSpec.adjunction.homEquiv X (Opposite.op A))).symm
      homEquiv_comp f g := by
        exact congrArg Quiver.Hom.unop
          (ΓSpec.adjunction.homEquiv_naturality_left_symm (Y := Opposite.op A) f g) }
  have := h.isRepresentable
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- The additive presentation of the sheaf of invertible global functions. -/
def GmAbelianSheaf : Sheaf Scheme.fppfTopology.{u} AddCommGrpCat.{u} :=
  let site : RingedSite.{u + 1, u, u} :=
    { C := Scheme.{u}, J := Scheme.fppfTopology.{u}, O := fppfFunctions.{u} }
  (sheafCompose site.J commGroupAddCommGroupEquivalence.{u}.functor).obj site.unitsSheaf

end FppfRepresentableGroupSchemeSheaf

end
