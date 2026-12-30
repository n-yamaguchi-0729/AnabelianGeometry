/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Basic

import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq
import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality

/-! # Identifying image places by a one-sided test on regular functions -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v w

namespace AlgebraicCurve.CurveModel

theorem imagePlaceOfSquare {K : Type u} [Field K] [IsAlgClosed K]
    {F : Type v} [Field F] [Algebra K F] {E : Type w} [Field E] [Algebra K E]
    (X : CurveModel K F) (Y : CurveModel K E) (f : X.C ⟶ Y.C) (a : E →+* F)
    (sq : X.C.fromSpecStalk (genericPoint X.C) ≫ f =
      Spec.map (CommRingCat.ofHom
        (X.ffEquiv.toRingHom.comp (a.comp Y.ffEquiv.symm.toRingHom))) ≫
        Y.C.fromSpecStalk (genericPoint Y.C))
    (p : {p : Spec (.of K) ⟶ X.C // p ≫ X.toBase = 𝟙 _})
    (q : {q : Spec (.of K) ⟶ Y.C // q ≫ Y.toBase = 𝟙 _})
    (atPoint : q.val (IsLocalRing.closedPoint K) = f (p.val (IsLocalRing.closedPoint K)))
    (R : Place K E)
    (regular : ∀ b, a b ∈ (X.pointEquivPlace p).toValuationSubring → b ∈ R.toValuationSubring) :
    Y.pointEquivPlace q = R := by
  let x := pointEquivClosedPoint X.toBase p
  have y : (pointEquivClosedPoint Y.toBase q).val = f x.val := atPoint
  obtain ⟨dense, pull⟩ := canonicalOfSquare f
    (X.ffEquiv.toRingHom.comp (a.comp Y.ffEquiv.symm.toRingHom)) sq
  apply Place.eq_of_toValuationSubring_le
  intro b hb
  apply regular
  change b ∈ (Y.placeOfPoint (pointEquivClosedPoint Y.toBase q)).toValuationSubring.toSubring at hb
  rw [← Y.range_stalk_eq, y] at hb
  obtain ⟨t, ht⟩ := hb
  change a b ∈ (X.placeOfPoint x).toValuationSubring.toSubring
  rw [← X.range_stalk_eq]
  refine ⟨f.stalkMap x.val t, X.ffEquiv.injective ?_⟩
  change X.ffEquiv (X.ffEquiv.symm (algebraMap _ X.C.functionField (f.stalkMap x.val t))) = _
  rw [RingEquiv.apply_symm_apply, ← f.functionFieldMap_algebraMap_stalk dense, pull]
  exact congrArg (fun z => X.ffEquiv (a z)) ht

theorem pointEquivPlace_comp_eq_congrRingEquiv_of_fromSpecStalk_comp_eq
    {K : Type u} [Field K] [IsAlgClosed K]
    {L₁ : Type v} [Field L₁] [Algebra K L₁] {L₂ : Type v} [Field L₂] [Algebra K L₂]
    (M₁ : CurveModel K L₁) (M₂ : CurveModel K L₂)
    (φ : L₁ ≃+* L₂) (hφ : ∀ a : K, φ (algebraMap K L₁ a) = algebraMap K L₂ a)
    (θ : M₁.C ⟶ M₂.C) [IsIso θ] (hθ : θ ≫ M₂.toBase = M₁.toBase)
    (hθgen : M₁.C.fromSpecStalk (genericPoint M₁.C) ≫ θ =
      Spec.map (CommRingCat.ofHom
        (M₁.ffEquiv.toRingHom.comp (φ.symm.toRingHom.comp M₂.ffEquiv.symm.toRingHom))) ≫
        M₂.C.fromSpecStalk (genericPoint M₂.C))
    (x : {q : Spec (CommRingCat.of K) ⟶ M₁.C // q ≫ M₁.toBase = 𝟙 _}) :
    M₂.pointEquivPlace ⟨x.val ≫ θ, by rw [Category.assoc, hθ, x.property]⟩ =
      Place.congrRingEquiv (e := φ) (he := hφ) (M₁.pointEquivPlace x) := by
  exact imagePlaceOfSquare M₁ M₂ θ φ.symm.toRingHom hθgen x
    ⟨x.val ≫ θ, by rw [Category.assoc, hθ, x.property]⟩
    (Scheme.Hom.comp_apply x.val θ _) (Place.congrRingEquiv φ hφ (M₁.pointEquivPlace x))
    (fun _ h => h)

end AlgebraicCurve.CurveModel
