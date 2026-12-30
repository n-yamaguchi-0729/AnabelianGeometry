/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField
public import Nyll.AnabelianGeometry.FunctionField.GraphModelProjection

/-! # Closed conditions on the two coordinates of a place correspondence -/

@[expose] public section

noncomputable section

universe u

open AlgebraicCurve AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter

namespace AnabelianGeometry.FunctionField

variable {K F G : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [Field G] [Algebra K G] (M : CurveModel K F) (N : CurveModel K G)

/-- The rational point of a product determined by two places. -/
def placePair (P : Place K F) (Q : Place K G) :
    Spec (.of K) ⟶ pullback M.toBase N.toBase :=
  pullback.lift (M.pointEquivPlace.symm P).val (N.pointEquivPlace.symm Q).val
    ((M.pointEquivPlace.symm P).property.trans (N.pointEquivPlace.symm Q).property.symm)

@[reassoc]
theorem placePair_fst (P : Place K F) (Q : Place K G) :
    placePair M N P Q ≫ pullback.fst M.toBase N.toBase = (M.pointEquivPlace.symm P).val :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem placePair_snd (P : Place K F) (Q : Place K G) :
    placePair M N P Q ≫ pullback.snd M.toBase N.toBase = (N.pointEquivPlace.symm Q).val :=
  pullback.lift_snd _ _ _

/-- Every closed condition holding at infinitely many places of a common cover
holds on all pairs in the image of that cover. -/
theorem closed_of_frequently_placePair
    {L : Type u} [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
    (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (hfin : FiniteAlong K f) (hgin : FiniteAlong K g)
    {Z : Set ↥(pullback M.toBase N.toBase)} (hz : IsClosed Z)
    (h : ∃ᶠ W : Place K L in cofinite,
      placePair M N (W.restrictAlong f hf) (W.restrictAlong g hg)
        (IsLocalRing.closedPoint K) ∈ Z) :
    ∀ W : Place K L,
      placePair M N (W.restrictAlong f hf) (W.restrictAlong g hg)
        (IsLocalRing.closedPoint K) ∈ Z := by
  obtain ⟨x, hx, hxf, -⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := L)
  obtain ⟨T⟩ := CurveModel.nonempty_of_perfectField K L ⟨x, hx, hxf⟩
  obtain ⟨a, ha, hfa⟩ := exists_projection_on_places M T f hf hfin
  obtain ⟨b, hb, hgb⟩ := exists_projection_on_places N T g hg hgin
  let t := pullback.lift a b (ha.trans hb.symm)
  have he (W : Place K L) : (T.pointEquivPlace.symm W).val ≫ t =
      placePair M N (W.restrictAlong f hf) (W.restrictAlong g hg) := by
    apply pullback.hom_ext
    · rw [Category.assoc, placePair_fst, show t ≫ pullback.fst _ _ = a from
        pullback.lift_fst _ _ _, hfa]
    · rw [Category.assoc, placePair_snd, show t ≫ pullback.snd _ _ = b from
        pullback.lift_snd _ _ _, hgb]
  have hall := closed_of_frequently_model_point T (hz.preimage t.continuous) (h.mono (by
    intro W hw
    rw [← he] at hw
    exact hw))
  intro W
  rw [← he]
  exact hall ((T.pointEquivPlace.symm W).val (IsLocalRing.closedPoint K))

end AnabelianGeometry.FunctionField
