/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ProperPointRelation
public import Nyll.AnabelianGeometry.FunctionField.GraphModelProjection

/-! # A proper parametrization of the two images of a finite correspondence -/

public section

open AlgebraicCurve AlgebraicGeometry CategoryTheory NeronModelInfra
open AnabelianGeometry.FunctionField

namespace AnabelianGeometry.FiniteField

universe u

variable {K F G L : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [Field G] [Algebra K G] [Field L] [Algebra K L]
  {J H : Scheme.{u}} {j : J ⟶ Spec (.of K)} {h : H ⟶ Spec (.of K)}
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A proper model for a function field over algebraically closed constants. -/
theorem nonempty_model_of_curve (K F : Type u) [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F] :
    Nonempty (CurveModel K F) := by
  obtain ⟨x, hx, hfin, -⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  exact CurveModel.nonempty_of_perfectField K F ⟨x, hx, hfin⟩

private theorem realize_restricted_abel (M : CurveModel K F) (T : CurveModel K L)
    (a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j) (x : Place K F → A)
    (hx : ∀ u, ∃ p : M.C ⟶ J, p ≫ j = M.toBase ∧ ∀ P : Place K F,
      (a (u + x P)).val = (M.pointEquivPlace.symm P).val ≫ p)
    (f : F →ₐ[K] L) (hf : f.toRingHom.IsIntegral) (hfin : FiniteAlong K f) :
    ∃ p : T.C ⟶ J, p ≫ j = T.toBase ∧ ∀ W : Place K L,
      (T.pointEquivPlace.symm W).val ≫ p = (a (x (W.restrictAlong f hf))).val := by
  obtain ⟨p, hp, h⟩ := hx 0
  obtain ⟨q, hq, h'⟩ := exists_projection_on_places M T f hf hfin
  refine ⟨q ≫ p, by rw [Category.assoc, hp, hq], fun W => ?_⟩
  rw [← Category.assoc, h', ← h, zero_add]

/-- Taking the two Abel images of all pairs on a common covering curve
gives a relation parametrized by a proper scheme. -/
theorem properPointRelation_of_common_cover (M : CurveModel K F) (N : CurveModel K G)
    (T : CurveModel K L) (a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j)
    (b : B ≃ SchemeHomOver (𝟙 (Spec (.of K))) h)
    (x : Place K F → A) (y : Place K G → B)
    (hx : ∀ u, ∃ p : M.C ⟶ J, p ≫ j = M.toBase ∧ ∀ P : Place K F,
      (a (u + x P)).val = (M.pointEquivPlace.symm P).val ≫ p)
    (hy : ∀ v, ∃ q : N.C ⟶ H, q ≫ h = N.toBase ∧ ∀ Q : Place K G,
      (b (v + y Q)).val = (N.pointEquivPlace.symm Q).val ≫ q)
    (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (hfin : FiniteAlong K f) (hgin : FiniteAlong K g) :
    ProperPointRelation a b (fun u v => ∃ W : Place K L,
      x (W.restrictAlong f hf) = u ∧ y (W.restrictAlong g hg) = v) := by
  obtain ⟨p, hp, hP⟩ := realize_restricted_abel M T a x hx f hf hfin
  obtain ⟨q, hq, hQ⟩ := realize_restricted_abel N T b y hy g hg hgin
  refine ⟨_, T.toBase, T.isProper, p, q, hp, hq, fun u v => ?_⟩
  constructor
  · rintro ⟨W, rfl, rfl⟩
    exact ⟨T.pointEquivPlace.symm W, hP W, hQ W⟩
  · rintro ⟨w, hw, hw'⟩
    have h₁ := hP (T.pointEquivPlace w)
    have h₂ := hQ (T.pointEquivPlace w)
    rw [T.pointEquivPlace.symm_apply_apply] at h₁ h₂
    exact ⟨T.pointEquivPlace w, a.injective (Subtype.ext (h₁.symm.trans hw)),
      b.injective (Subtype.ext (h₂.symm.trans hw'))⟩

end AnabelianGeometry.FiniteField
