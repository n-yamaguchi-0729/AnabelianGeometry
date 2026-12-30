/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Pic0SchemePoints

/-! # Translated Abel morphisms with the given place coordinates -/

public section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace JacobianVarieties.Picard

universe u v

/-- The same proper model and the same additive coordinates realize all
translates of the Abel map, indexed by the original places. -/
theorem exists_pic0_translatedAbelPoints
    {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F) (p : Place K F) :
    ∃ (J : Scheme.{u}) (j : J ⟶ Spec (.of K)), IsProper j ∧ IsSeparated j ∧
    ∃ (e : Pic0 K F ≃ SchemeHomOver (𝟙 (Spec (.of K))) j) (add : pullback j j ⟶ J),
      add ≫ j = pullback.fst j j ≫ j ∧
      (∀ u v : Pic0 K F, (e (u + v)).val =
        pullback.lift (e u).val (e v).val ((e u).property.trans (e v).property.symm) ≫ add) ∧
      ∀ a : Pic0 K F, ∃ aj : M.C ⟶ J, aj ≫ j = M.toBase ∧
        ∀ P : Place K F, (e (a + Pic0.placeDifference p
          (IsCurveOver.deg_eq_one_of_isAlgClosed p) P)).val =
            (M.pointEquivPlace.symm P).val ≫ aj := by
  obtain ⟨J, j, hProper, hSep, _, _, e, aj, add, _, haj, hadd, _, hpoint, hAdd, _, hTrans⟩ :=
    exists_pic0_schemePoints M p
  refine ⟨J, j, hProper, hSep, e, add, hadd, hAdd, ?_⟩
  intro a
  obtain ⟨τ, hτ, h⟩ := hTrans a
  refine ⟨aj ≫ τ.hom, by rw [Category.assoc, hτ, haj], ?_⟩
  intro P
  have hP := hpoint (M.pointEquivPlace.symm P)
  rw [Equiv.apply_symm_apply] at hP
  rw [add_comm a, h, hP, Category.assoc]

end JacobianVarieties.Picard
