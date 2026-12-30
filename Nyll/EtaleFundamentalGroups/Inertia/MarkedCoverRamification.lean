module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Places.Ramification.CardFiberOverMulRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.Ramification.GaloisPlaceFiber
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

/-! # Ramification indices of matched actual place fibres -/

public section

noncomputable section

open AlgebraicCurve

namespace EtaleFundamentalGroups.Inertia

private theorem card_galoisPlaceFiber
    {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] [IsGalois F L] (p : Place k F) :
    Nat.card (Place.galoisPlaceFiber (L := L) p) = (p.fiberOver L).card := by
  let e : Place.galoisPlaceFiber (L := L) p ≃ (p.fiberOver L : Set (Place k L)) :=
    Equiv.subtypeEquivRight (fun _ => (Finset.mem_coe.trans (Place.mem_fiberOver p)).symm)
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

/-- The matching native deck groups and actual place fibres determine the same
ramification index at any pair of their places over algebraically closed constants. -/
theorem markedCoverPlaceFiber_ramificationIndex_eq
    {k F₁ F₂ L₁ L₂ : Type*} [Field k] [IsAlgClosed k]
    [Field F₁] [Field F₂] [Field L₁] [Field L₂]
    [Algebra k F₁] [Algebra k F₂] [Algebra k L₁] [Algebra k L₂]
    [Algebra F₁ L₁] [Algebra F₂ L₂] [IsScalarTower k F₁ L₁] [IsScalarTower k F₂ L₂]
    [IsCurveOver k F₁] [IsCurveOver k F₂] [IsCurveOver k L₁] [IsCurveOver k L₂]
    [FiniteDimensional F₁ L₁] [FiniteDimensional F₂ L₂] [IsGalois F₁ L₁] [IsGalois F₂ L₂]
    (p₁ : Place k F₁) (p₂ : Place k F₂)
    (e : Gal(L₁/F₁) ≃* Gal(L₂/F₂))
    (t : Place.galoisPlaceFiber (L := L₁) p₁ ≃ Place.galoisPlaceFiber (L := L₂) p₂)
    (w₁ : Place.galoisPlaceFiber (L := L₁) p₁)
    (w₂ : Place.galoisPlaceFiber (L := L₂) p₂) :
    w₁.val.ramificationIndex F₁ = w₂.val.ramificationIndex F₂ := by
  have hne : 0 < (p₁.fiberOver L₁).card := Finset.card_pos.mpr
    ⟨w₁.val, (Place.mem_fiberOver p₁).mpr w₁.property⟩
  have hcard : (p₁.fiberOver L₁).card = (p₂.fiberOver L₂).card :=
    (card_galoisPlaceFiber p₁).symm.trans ((Nat.card_congr t).trans (card_galoisPlaceFiber p₂))
  have hdeg : Module.finrank F₁ L₁ = Module.finrank F₂ L₂ :=
    ((IsGalois.card_aut_eq_finrank F₁ L₁).symm.trans (Nat.card_congr e.toEquiv)).trans
      (IsGalois.card_aut_eq_finrank F₂ L₂)
  have hi₁ : w₁.val.inertiaDeg F₁ = 1 := by
    have h := w₁.val.deg_restrict_mul_inertiaDeg (F := F₁)
    rw [IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed, one_mul] at h
    exact h
  have hi₂ : w₂.val.inertiaDeg F₂ = 1 := by
    have h := w₂.val.deg_restrict_mul_inertiaDeg (F := F₂)
    rw [IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed, one_mul] at h
    exact h
  have hr₁ := Place.card_fiberOver_mul_ramificationIndex_mul_inertiaDeg p₁ w₁.val w₁.property
  have hr₂ := Place.card_fiberOver_mul_ramificationIndex_mul_inertiaDeg p₂ w₂.val w₂.property
  rw [hi₁, mul_one] at hr₁
  rw [hi₂, mul_one, ← hcard] at hr₂
  exact Nat.eq_of_mul_eq_mul_left hne ((hr₁.trans hdeg).trans hr₂.symm)

end EtaleFundamentalGroups.Inertia
