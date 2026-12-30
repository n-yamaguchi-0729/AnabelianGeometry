/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import StacksFrontier.CategoryTheory.MorphismProperty.OverObjFiniteProducts

/-!
# Morphism properties of finite wide pullbacks

A finite wide pullback is a finite product in the slice over its base. The Stacks theorem on
finite products of slice objects therefore applies to the base map.
-/

@[expose] public section

namespace AlgebraicCurves.Foundations.CategoryTheory.Proofs
namespace CategoryTheory_MorphismProperty_widePullback_base

universe v u

open _root_.CategoryTheory _root_.CategoryTheory.Limits

namespace WidePullbackAux

section Fan

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C]

/-- Read the chosen wide pullback as a fan in the slice over the common base. -/
noncomputable def widePullbackFan {J : Type} [Finite J] {S : C}
    (X : J → C) (f : ∀ j, X j ⟶ S) : Fan (fun j => Over.mk (f j)) :=
  (Over.ConstructProducts.conesEquiv S (Discrete.functor fun j => Over.mk (f j))).functor.obj
    (limit.cone (WidePullbackShape.wideCospan S X f))

/-- The fan in the slice inherits the wide pullback's universal property. -/
noncomputable def widePullbackFanIsLimit {J : Type} [Finite J] {S : C}
    (X : J → C) (f : ∀ j, X j ⟶ S) : IsLimit (widePullbackFan X f) :=
  IsLimit.ofRightAdjoint
    (Over.ConstructProducts.conesEquiv S (Discrete.functor fun j => Over.mk
      (f j))).symm.toAdjunction
    (limit.isLimit (WidePullbackShape.wideCospan S X f))

theorem isIso_base_of_isEmpty {J : Type} [Finite J] [IsEmpty J] {S : C} (X : J → C)
    (f : ∀ j, X j ⟶ S) : IsIso (WidePullback.base f) := by
  let h := widePullbackFanIsLimit X f
  have ht : IsTerminal (Over.mk (WidePullback.base f)) :=
    IsTerminal.ofUniqueHom
      (fun Y => h.lift (Fan.mk Y fun j => isEmptyElim j))
      (fun _ _ => h.hom_ext fun j => isEmptyElim j.as)
  let e := ht.uniqueUpToIso (Over.mkIdTerminal (X := S))
  have he : e.hom.left = WidePullback.base f :=
    (Category.comp_id _).symm.trans (Over.w e.hom)
  exact he ▸ ((Over.forget S).mapIso e).isIso_hom

end Fan

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasFiniteWidePullbacks C]

/-- The comparison with a binary pullback, as an isomorphism over the common base. -/
noncomputable def succIsoOver {S : C} {r : ℕ} (X : Fin (r + 1) → C)
    (f : ∀ i, X i ⟶ S) :
    Over.mk (WidePullback.base f) ≅
      Over.mk (pullback.snd (f 0) (WidePullback.base fun i : Fin r => f i.succ) ≫
        WidePullback.base fun i : Fin r => f i.succ) := by
  let tail : Fan (fun i : Fin r => Over.mk (f i.succ)) :=
    widePullbackFan (fun i : Fin r => X i.succ) (fun i => f i.succ)
  let b : BinaryFan (Over.mk (f 0)) tail.pt :=
    pullbackConeEquivBinaryFan.functor.obj (pullback.cone (f 0) (WidePullback.base fun i : Fin r =>
      f i.succ))
  let hb : IsLimit b := (pullback.isLimit _ _).pullbackConeEquivBinaryFanFunctor
  let e := (widePullbackFanIsLimit X f).conePointUniqueUpToIso
    (extendFanIsLimit (fun i => Over.mk (f i)) (widePullbackFanIsLimit _ _) hb)
  let g := WidePullback.base fun i : Fin r => f i.succ
  have hp : pullback.fst (f 0) g ≫ f 0 = pullback.snd (f 0) g ≫ g := pullback.condition
  exact e ≪≫ Over.isoMk (Iso.refl _) ((Category.id_comp _).trans hp.symm)

/-- Express the wide pullback as a binary pullback of its first leg and all remaining legs. -/
noncomputable def succIsoPullback {S : C} {r : ℕ} (X : Fin (r + 1) → C) (f : ∀ i, X i ⟶ S) :
    widePullback S X f ≅
      pullback (f 0) (WidePullback.base fun i : Fin r => f i.succ) :=
  (Over.forget S).mapIso (succIsoOver X f)

@[reassoc (attr := simp)]
theorem succIsoPullback_hom_snd_base {S : C} {r : ℕ} (X : Fin (r + 1) → C) (f : ∀ i, X i ⟶ S) :
    (succIsoPullback X f).hom ≫ pullback.snd _ _ ≫ (WidePullback.base fun i : Fin r => f i.succ) =
      WidePullback.base f :=
  Over.w (succIsoOver X f).hom

end WidePullbackAux

namespace MorphismPropertyAux

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasFiniteWidePullbacks C]

theorem widePullback_base_aux {P : MorphismProperty C} [P.IsMultiplicative]
    [P.IsStableUnderBaseChange]
    {S : C} : ∀ {r : ℕ} (X : Fin r → C) (f : ∀ i, X i ⟶ S), (∀ i, P (f i)) →
      P (WidePullback.base f) := by
  intro _ X f hf
  let _ : (P.overObj (X := S)).IsClosedUnderFiniteProducts :=
    P.isClosedUnderFiniteProducts_overObj S
  exact (P.overObj (X := S)).prop_of_isLimit (WidePullbackAux.widePullbackFanIsLimit X f)
    (fun i => hf i.as)

end MorphismPropertyAux

theorem _root_.CategoryTheory.MorphismProperty.widePullback_base
    {C : Type u} [Category.{v} C] [HasPullbacks C] [HasFiniteWidePullbacks C]
    {P : MorphismProperty C} [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {S : C} {r : ℕ} (X : Fin r → C) (f : ∀ i, X i ⟶ S) (hf : ∀ i, P (f i)) :
    P (WidePullback.base f) :=
  MorphismPropertyAux.widePullback_base_aux X f hf

end CategoryTheory_MorphismProperty_widePullback_base
end AlgebraicCurves.Foundations.CategoryTheory.Proofs
