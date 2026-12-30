/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
import StacksFrontier.AlgebraicGeometry.PushforwardRegularity.OpenBaseChange
import StacksFrontier.AlgebraicGeometry.ConormalAffineShape.PullbackIso

/-! Local freeness of a pushforward can be checked on Cartesian neighborhoods. -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

/-- The direct image is locally free of rank `n` if its base change to a neighborhood of
each point is locally free of rank `n`. -/
theorem isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback
    {X T : Scheme.{u}} (π : X ⟶ T) (F : X.Modules) (n : ℕ)
    (h : ∀ y : T, ∃ (W : T.Opens), y ∈ W ∧ ∃ (W' X' : Scheme.{u}) (e : W' ≅ W.toScheme)
      (π' : X' ⟶ W') (g' : X' ⟶ X), IsPullback g' π' π (e.hom ≫ W.ι) ∧
        IsLocallyFreeOfRank n ((pushforward π').obj ((pullback g').obj F))) :
    IsLocallyFreeOfRank n ((pushforward π).obj F) := by
  apply IsLocallyFreeOfRank.of_forall_exists_opens
  intro y
  obtain ⟨W, hy, W', X', e, π', g', sq, hfree⟩ := h y
  refine ⟨W, hy, ?_⟩
  let p := π' ≫ e.hom
  have cart : IsPullback g' p π W.ι :=
    sq.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simp only [p, Iso.refl_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.comp_id])
  let std := IsPullback.of_hasPullback π W.ι
  let θ := IsPullback.isoIsPullback _ _ cart std
  have left_eq : θ.hom ≫ Limits.pullback.fst π W.ι = g' :=
    IsPullback.isoIsPullback_hom_fst _ _ cart std
  have right_eq : θ.hom ≫ Limits.pullback.snd π W.ι = p :=
    IsPullback.isoIsPullback_hom_snd _ _ cart std
  let : IsOpenImmersion g' := MorphismProperty.of_isPullback cart.flip inferInstance
  let κ : Stacks.AlgebraicGeometry.OpenBaseChange.RestrictPushforwardIso g' p π W.ι :=
    Stacks.AlgebraicGeometry.OpenBaseChange.restrictPushforwardIsoPullback π W ≪≫
      (Stacks.AlgebraicGeometry.OpenBaseChange.compIsoOfIso θ
        (Limits.pullback.fst π W.ι) (Limits.pullback.snd π W.ι)).symm ≪≫
      Functor.isoWhiskerRight (restrictFunctorCongr left_eq) _ ≪≫
      Functor.isoWhiskerLeft _ (pushforwardCongr right_eq)
  let comparison := (Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans cart.w).app F
  let : IsIso comparison :=
    Stacks.AlgebraicGeometry.OpenBaseChange.isIso_baseChangeNatTrans_app κ cart.w F
  let M := (pullback g').obj F
  exact IsLocallyFreeOfRank.of_iso
    ((Stacks.Conormal.AffineShape.pullbackIsoPushforwardInv e.symm).app ((pushforward π').obj M) ≪≫
      (pushforwardComp π' e.hom).app M ≪≫ (asIso comparison).symm) (hfree.pullback e.inv)

end AlgebraicGeometry.Scheme.Modules
