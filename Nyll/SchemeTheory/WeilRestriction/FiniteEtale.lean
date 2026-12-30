/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.WeilRestriction.Affine
public import Nyll.SchemeTheory.WeilRestriction.BaseChange
public import Nyll.SchemeTheory.WeilRestriction.Sheaf
public import Mathlib.AlgebraicGeometry.Cover.Directed
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleInternalHom

/-!
# Finite étale internal Hom over arbitrary schemes

Stacks Tag 0BL7 represents the functor defined using the product with the
source in the first position. Braiding identifies it with our right tensor
convention. The relative base-change comparison then transports the chosen
representation to every scheme over the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace SchemeTheory.WeilRestriction

variable (S : Scheme.{u}) (U V : FiniteEtale S)

/-- The finite etale scheme representing the relative internal Hom of U and V on a chart of
the directed affine cover of S. -/
def finiteEtaleInternalHomCoverRepresenter (i : S.directedAffineCover.I₀) :
    FiniteEtale (S.directedAffineCover.X i) := by
  letI : IsAffine (S.directedAffineCover.X i) :=
    i.property
  exact affineFiniteEtaleInternalHomRepresenter (S.directedAffineCover.X i)
    ((FiniteEtale.pullback (S.directedAffineCover.f i)).obj U)
    ((FiniteEtale.pullback (S.directedAffineCover.f i)).obj V)

/-- The representation of the relative internal Hom restricted to an affine-cover chart by
its finite etale local representer. -/
def finiteEtaleInternalHomCoverRepresentable (i : S.directedAffineCover.I₀) :
    ((Over.map (S.directedAffineCover.f i)).op ⋙
      relativeInternalHomFunctor ((FiniteEtale.forget S).obj U)
        ((FiniteEtale.forget S).obj V)).RepresentableBy
          ((FiniteEtale.forget (S.directedAffineCover.X i)).obj
            (finiteEtaleInternalHomCoverRepresenter S U V i)) := by
  letI : IsAffine (S.directedAffineCover.X i) :=
    i.property
  exact (affineFiniteEtaleInternalHomRepresentable (S.directedAffineCover.X i)
    ((FiniteEtale.pullback (S.directedAffineCover.f i)).obj U)
    ((FiniteEtale.pullback (S.directedAffineCover.f i)).obj V)).ofIso
      (relativeInternalHomBaseChangeIso (S.directedAffineCover.f i)
        ((FiniteEtale.forget S).obj U) ((FiniteEtale.forget S).obj V)).symm

/-- The Stacks internal Hom represents the right-tensor presheaf. -/
theorem exists_finiteEtaleInternalHom :
    ∃ W : FiniteEtale S, Nonempty
      ((relativeInternalHomFunctor ((FiniteEtale.forget S).obj U)
        ((FiniteEtale.forget S).obj V)).RepresentableBy ((FiniteEtale.forget S).obj W)) := by
  let A := (FiniteEtale.forget S).obj U
  let B := (FiniteEtale.forget S).obj V
  have : IsFiniteEtale A.hom := U.prop
  have : IsFiniteEtale B.hom := V.prop
  obtain ⟨W, hf, he, ⟨e⟩⟩ := Stacks.FundamentalGroup.exists_finiteEtale_internalHom S A B
  let Z : FiniteEtale S := { toComma := W, prop := IsFiniteEtale.of_stacks ⟨hf, he⟩ }
  let : BraidedCategory (Over S) := Over.braidedCategory S
  let i := (BraidedCategory.tensorLeftIsoTensorRight A).symm ≪≫
    CartesianMonoidalCategory.tensorLeftIsoProd A
  exact ⟨Z, ⟨Functor.representableByEquiv.symm
    (e ≪≫ Functor.isoWhiskerRight (NatIso.op i) (yoneda.obj B))⟩⟩

/-- The finite étale scheme representing the relative internal Hom of `U` and `V`. -/
def finiteEtaleInternalHomRepresenter : FiniteEtale S :=
  (exists_finiteEtaleInternalHom S U V).choose

/-- The chosen scheme represents internal Hom on all schemes over the base. -/
def finiteEtaleInternalHomRepresentable :
    (relativeInternalHomFunctor ((FiniteEtale.forget S).obj U)
      ((FiniteEtale.forget S).obj V)).RepresentableBy
        ((FiniteEtale.forget S).obj (finiteEtaleInternalHomRepresenter S U V)) :=
  (exists_finiteEtaleInternalHom S U V).choose_spec.some

/-- Pulling back the representing finite étale scheme represents the pulled-back internal Hom. -/
def finiteEtaleInternalHomBaseChangeRepresentable {S T : Scheme.{u}}
    (f : T ⟶ S) (U V : FiniteEtale S) :
    (relativeInternalHomFunctor
      ((FiniteEtale.forget T).obj ((FiniteEtale.pullback f).obj U))
      ((FiniteEtale.forget T).obj ((FiniteEtale.pullback f).obj V))).RepresentableBy
        ((FiniteEtale.forget T).obj ((FiniteEtale.pullback f).obj
          (finiteEtaleInternalHomRepresenter S U V))) :=
  relativeInternalHomRepresentableBaseChange f
    (U := (FiniteEtale.forget S).obj U) (V := (FiniteEtale.forget S).obj V)
    (W := (FiniteEtale.forget S).obj (finiteEtaleInternalHomRepresenter S U V))
    (finiteEtaleInternalHomRepresentable S U V)

end SchemeTheory.WeilRestriction
