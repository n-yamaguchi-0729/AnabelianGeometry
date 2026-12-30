/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Mathlib.AlgebraicGeometry.Restrict

/-! # The closed chart of the whole proper family -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The closed fibre of the literal top open, as a chart in its specified
proper model. -/
def properClosedTopChart
    {X S T P : Scheme.{u}} (c : X ⟶ S) (s : T ⟶ S) (e : P ≅ pullback c s) :
    pullback s ((⊤ : X.Opens).ι ≫ c) ⟶ P :=
  coefficientModelMap s c (⊤ : X.Opens).ι ≫ (pullbackSymmetry s c).hom ≫ e.inv

instance properClosedTopChart_isIso
    {X S T P : Scheme.{u}} (c : X ⟶ S) (s : T ⟶ S) (e : P ≅ pullback c s) :
    IsIso (properClosedTopChart c s e) := by
  let q : X.Opens := ⊤
  let : IsIso q.ι := (Scheme.topIso X).isIso_hom
  let : IsIso (coefficientModelMap s c q.ι) :=
    (MorphismProperty.isomorphisms Scheme.{u}).of_isPullback
      (coefficientBaseChange_isPullback s c q.ι).flip inferInstance
  exact inferInstanceAs
    (IsIso (coefficientModelMap s c q.ι ≫ (pullbackSymmetry s c).hom ≫ e.inv))

/-- The top chart compares the same open and proper family projections. -/
theorem properClosedTopChart_comp_familyProjection
    {X S T P : Scheme.{u}} (c : X ⟶ S) (s : T ⟶ S) (e : P ≅ pullback c s) :
    pullback.snd s ((⊤ : X.Opens).ι ≫ c) ≫ (⊤ : X.Opens).ι =
      (properClosedTopChart c s e ≫ e.hom) ≫ pullback.fst c s := by
  have h : properClosedTopChart c s e ≫ e.hom =
      coefficientModelMap s c (⊤ : X.Opens).ι ≫ (pullbackSymmetry s c).hom := by
    rw [properClosedTopChart, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  rw [h, Category.assoc, pullbackSymmetry_hom_comp_fst]
  exact (pullback.lift_snd _ _ _).symm

end AnabelianGeometry.WeightFiltration
