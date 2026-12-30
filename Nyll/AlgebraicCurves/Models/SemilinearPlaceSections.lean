/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso

/-! # Semilinear model isomorphisms on the sections attached to places -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicCurve.CurveModel

universe u v w

/-- Over algebraically closed constants, an order-preserving field comparison gives
a semilinear model isomorphism on the specified place coordinates. The scalar twist
on the source of each section is the one from the field comparison. -/
theorem exists_semilinear_iso_of_place_order
    {L : Type u} [Field L] [IsAlgClosed L]
    {F₁ : Type v} {F₂ : Type w} [Field F₁] [Field F₂]
    [Algebra L F₁] [Algebra L F₂]
    (M₁ : CurveModel L F₁) (M₂ : CurveModel L F₂)
    (e : Place L F₁ ≃ Place L F₂) (σ : L ≃+* L) (ψ : F₁ ≃+* F₂)
    (hcoeff : ∀ a, ψ (algebraMap L F₁ a) = algebraMap L F₂ (σ a))
    (hord : ∀ W z, (e W).ord (ψ z) = W.ord z) :
    ∃ t : M₁.C ≅ M₂.C,
      (t.hom ≫ M₂.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = M₁.toBase) ∧
      ∀ W, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (M₁.pointEquivPlace.symm W).val ≫ t.hom = (M₂.pointEquivPlace.symm (e W)).val := by
  obtain ⟨t, ht, hfield⟩ := exists_semilinear_iso_functionFieldMap_eq σ ψ hcoeff M₁ M₂
  refine ⟨t, ht, ?_⟩
  intro W
  let p := M₁.pointEquivPlace.symm W
  let q := M₂.pointEquivPlace.symm (e W)
  let S : Spec (.of L) ≅ Spec (.of L) := Scheme.Spec.mapIso σ.toCommRingCatIso.op
  change t.hom ≫ M₂.toBase ≫ S.hom = M₁.toBase at ht
  change S.hom ≫ p.val ≫ t.hom = q.val
  refine ext_of_apply_closedPoint_eq M₂.toBase ?_ q.property ?_
  · apply (cancel_mono S.hom).mp
    simp only [Category.assoc, ht, p.property, Category.comp_id, Category.id_comp]
  · let a := IsLocalRing.closedPoint L
    have he : e (M₁.pointEquivPlace p) = M₂.pointEquivPlace q := by
      rw [show M₁.pointEquivPlace p = W from M₁.pointEquivPlace.apply_symm_apply W]
      exact (M₂.pointEquivPlace.apply_symm_apply (e W)).symm
    have h := iso_apply_closedPoint_of_functionFieldMap ψ e hord M₁ M₂ t hfield
      (pointEquivClosedPoint M₁.toBase p)
    change t.hom (p.val a) = (M₂.placeEquiv.symm (e (M₁.pointEquivPlace p))).val at h
    rw [he] at h
    change t.hom (p.val a) =
      (M₂.placeEquiv.symm (M₂.placeEquiv (pointEquivClosedPoint M₂.toBase q))).val at h
    rw [M₂.placeEquiv.symm_apply_apply] at h
    change t.hom (p.val (S.hom a)) = q.val a
    rw [Subsingleton.elim (S.hom a) a]
    exact h

end AlgebraicCurve.CurveModel
