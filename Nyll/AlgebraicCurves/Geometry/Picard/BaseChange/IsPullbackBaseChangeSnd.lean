/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
The pullback square associated with baseChangeSnd along a relative scheme morphism.
-/

@[expose] public section

namespace AlgebraicGeometry.RelPicard

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

theorem isPullback_baseChangeSnd
    {R : Type u} [CommRing R] {C T T' : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : SchemeHomOver t' t) :
    IsPullback (baseChangeSnd c ψ) (pullback.snd c t') (pullback.snd c t) ψ.val := by
  let e : pullback c t' ≅ pullback (pullback.snd c t) ψ.val :=
    pullback.congrHom rfl ψ.property.symm ≪≫ (pullbackLeftPullbackSndIso c t ψ.val).symm
  refine IsPullback.of_iso_pullback ⟨BaseChange.baseChangeSnd_snd' (cc := c) (ψ := ψ)⟩ e ?_ ?_
  · apply pullback.hom_ext
    · simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        pullbackLeftPullbackSndIso_inv_fst, pullback.congrHom_hom, pullback.lift_fst,
        Category.comp_id, BaseChange.baseChangeSnd_fst']
    · simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        pullbackLeftPullbackSndIso_inv_fst_snd, pullback.congrHom_hom, pullback.lift_snd_assoc,
        Category.id_comp, BaseChange.baseChangeSnd_snd']
  · simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      pullbackLeftPullbackSndIso_inv_snd_snd, pullback.congrHom_hom, pullback.lift_snd,
      Category.comp_id]

/-- Base change along the same family preserves a pullback square over the base. -/
theorem isPullback_baseChangeSnd_of_isPullback
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {X U V W : Scheme.{u}} {x : X ⟶ Spec (CommRingCat.of R)}
    {uS : U ⟶ Spec (CommRingCat.of R)} {vS : V ⟶ Spec (CommRingCat.of R)}
    {wS : W ⟶ Spec (CommRingCat.of R)}
    (u : SchemeHomOver uS x) (v : SchemeHomOver vS x)
    (a : SchemeHomOver wS uS) (b : SchemeHomOver wS vS)
    (h : IsPullback a.val b.val u.val v.val) :
    IsPullback (baseChangeSnd c a) (baseChangeSnd c b) (baseChangeSnd c u) (baseChangeSnd c v) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_baseChangeSnd c v)
  · rw [(isPullback_baseChangeSnd c b).w, (isPullback_baseChangeSnd c u).w]
    exact (isPullback_baseChangeSnd c a).paste_vert h
  · simpa only [baseChangeSnd_comp] using
      congrArg (fun ψ : SchemeHomOver wS x => baseChangeSnd c ψ)
        (show postComp u a = postComp v b from Subtype.ext h.w)

end AlgebraicGeometry.RelPicard
