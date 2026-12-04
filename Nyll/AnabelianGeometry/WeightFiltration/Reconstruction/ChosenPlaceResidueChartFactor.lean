/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap

/-! # The residue chart of the chosen marked open -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The residue immersion of the chosen full open factors through the
actual residue of its single-pole chart, with the same two projections. -/
theorem chosenMarkedOpen_residueChartFactor
    {A B C U X : Scheme} (s : A ⟶ B) (f : C ⟶ B) (g : U ⟶ B)
    (i : X ⟶ C) (q : U ⟶ C) (u : X ⟶ U)
    (hq : q ≫ f = g) (hu : u ≫ q = i) (hBase : u ≫ g = i ≫ f) :
    ∃ (qₛ : pullback s g ⟶ pullback s f) (uₛ : pullback s (i ≫ f) ⟶ pullback s g),
      qₛ ≫ pullback.fst s f = pullback.fst s g ∧
      qₛ ≫ pullback.snd s f = pullback.snd s g ≫ q ∧
      IsPullback qₛ (pullback.snd s g) (pullback.snd s f) q ∧
      uₛ ≫ pullback.fst s g = pullback.fst s (i ≫ f) ∧
      uₛ ≫ pullback.snd s g = pullback.snd s (i ≫ f) ≫ u ∧
      uₛ ≫ qₛ = coefficientModelMap s f i := by
  let qₛ := pullback.lift (pullback.fst s g) (pullback.snd s g ≫ q)
    (show pullback.fst s g ≫ s = (pullback.snd s g ≫ q) ≫ f from by
      rw [Category.assoc (pullback.snd s g) q f, hq]
      exact pullback.condition)
  have hq₁ : qₛ ≫ pullback.fst s f = pullback.fst s g := pullback.lift_fst _ _ _
  have hq₂ : qₛ ≫ pullback.snd s f = pullback.snd s g ≫ q := pullback.lift_snd _ _ _
  have hCart : IsPullback qₛ (pullback.snd s g) (pullback.snd s f) q := by
    refine IsPullback.of_right ?_ hq₂ (IsPullback.of_hasPullback s f)
    rw [hq₁, hq]
    exact IsPullback.of_hasPullback s g
  let uₛ := pullback.lift (pullback.fst s (i ≫ f)) (pullback.snd s (i ≫ f) ≫ u)
    (show pullback.fst s (i ≫ f) ≫ s = (pullback.snd s (i ≫ f) ≫ u) ≫ g from by
      rw [Category.assoc (pullback.snd s (i ≫ f)) u g, hBase]
      exact pullback.condition)
  have hu₁ : uₛ ≫ pullback.fst s g = pullback.fst s (i ≫ f) := pullback.lift_fst _ _ _
  have hu₂ : uₛ ≫ pullback.snd s g = pullback.snd s (i ≫ f) ≫ u := pullback.lift_snd _ _ _
  refine ⟨qₛ, uₛ, hq₁, hq₂, hCart, hu₁, hu₂, ?_⟩
  apply pullback.hom_ext
  · have hi₁ : coefficientModelMap s f i ≫ pullback.fst s f = pullback.fst s (i ≫ f) :=
      pullback.lift_fst _ _ _
    simp only [Category.assoc, hq₁, hu₁, hi₁]
  · have hi₂ : coefficientModelMap s f i ≫ pullback.snd s f = pullback.snd s (i ≫ f) ≫ i :=
      pullback.lift_snd _ _ _
    calc
      _ = (uₛ ≫ pullback.snd s g) ≫ q := by simp only [Category.assoc, hq₂]
      _ = pullback.snd s (i ≫ f) ≫ i := by rw [hu₂, Category.assoc, hu]
      _ = _ := hi₂.symm

end AnabelianGeometry.WeightFiltration
