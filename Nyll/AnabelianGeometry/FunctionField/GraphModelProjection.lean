/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen
public import Nyll.AlgebraicCurves.Models.FunctionFields.FiniteFlatHomAlgHom
public import Nyll.AlgebraicCurves.Models.Points.HomPointPlaceRestrictEq
public import Nyll.AnabelianGeometry.FunctionField.GraphPersistence

/-! # Realizing the projections of a correspondence on proper curve models -/

public section

noncomputable section

universe u

open AlgebraicCurve AlgebraicGeometry CategoryTheory Filter

namespace AnabelianGeometry.FunctionField

variable {K F L : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [Field L] [Algebra K L]

/-- Restriction of places along a finite embedding is induced by a model morphism. -/
theorem exists_projection_on_places (M : CurveModel K F) (T : CurveModel K L)
    (f : F →ₐ[K] L) (hf : f.toRingHom.IsIntegral) (hfin : FiniteAlong K f) :
    ∃ p : T.C ⟶ M.C, p ≫ M.toBase = T.toBase ∧
      ∀ W : Place K L, (T.pointEquivPlace.symm W).val ≫ p =
        (M.pointEquivPlace.symm (W.restrictAlong f hf)).val := by
  obtain ⟨p, hp, -, -, -, -, -, image, -⟩ :=
    CurveModel.exists_finite_flat_hom_of_algHom M T f hf hfin
  refine ⟨p, hp, fun W => ?_⟩
  let a := T.pointEquivPlace.symm W
  let b : {s : Spec (.of K) ⟶ M.C // s ≫ M.toBase = 𝟙 _} :=
    ⟨a.val ≫ p, by rw [Category.assoc, hp]; exact a.property⟩
  have h := CurveModel.pointRestriction M T f hf p image a b rfl
  rw [show T.pointEquivPlace a = W from T.pointEquivPlace.apply_symm_apply W] at h
  exact congrArg Subtype.val (M.pointEquivPlace.symm_apply_eq.mpr h).symm

/-- The centers of any infinite collection of places are Zariski dense. -/
theorem closed_of_frequently_model_point (T : CurveModel K L)
    {Z : Set T.C} (hz : IsClosed Z)
    (h : ∃ᶠ W : Place K L in cofinite,
      (T.pointEquivPlace.symm W).val (IsLocalRing.closedPoint K) ∈ Z) :
    ∀ x : T.C, x ∈ Z := by
  intro x
  by_contra hx
  let U : T.C.Opens := ⟨Zᶜ, hz.isOpen_compl⟩
  have hf : Z.Finite := by
    have hm := finite_compl_of_isOpen T.toBase U ⟨x, hx⟩
    exact hm.subset (fun _ h => fun hn => hn h)
  let c (W : Place K L) : T.C := (T.pointEquivPlace.symm W).val (IsLocalRing.closedPoint K)
  have hi : Function.Injective c := by
    intro v w hv
    apply T.pointEquivPlace.symm.injective
    apply (pointEquivClosedPoint T.toBase).injective
    exact Subtype.ext hv
  exact (frequently_cofinite_iff_infinite.mp h) (hf.preimage hi.injOn)

end AnabelianGeometry.FunctionField
