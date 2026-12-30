/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerTripleCycle
public import Nyll.SchemeTheory.FiniteEtale.RelativePullbackGluing

/-! # Gluing the finite étale Kummer charts after arbitrary base change -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace EtaleFundamentalGroups.Kummer.AffineKummerChartData

universe u

variable {X T : Scheme.{u}} [X.IsSeparated] {n : ℕ} (D : AffineKummerChartData X n)

theorem pullback_transition_diagonal (ψ : T ⟶ X) (i : X) :
    (Over.pullback ψ).map (D.transition i i) = 𝟙 ((Over.pullback ψ).obj (D.pair (i, i))) :=
  (congrArg (fun f ↦ (Over.pullback ψ).map f) (D.transition_diagonal i)).trans
    ((Over.pullback ψ).map_id _)

theorem pullback_nativeTripleTransition_cycle (ψ : T ⟶ X) (i j k : X) :
    (Over.pullback ψ).map (D.nativeTripleTransition i j k ≫ D.nativeTripleTransition j k i ≫
      D.nativeTripleTransition k i j) =
      𝟙 ((Over.pullback ψ).obj (pullback (D.inclusion i j) (D.inclusion i k))) :=
  (congrArg (fun f ↦ (Over.pullback ψ).map f) (D.nativeTripleTransition_cycle i j k)).trans
    ((Over.pullback ψ).map_id _)

/-- The actual scheme gluing data of the affine Kummer charts after base change. -/
noncomputable def gluingData (ψ : T ⟶ X) : Scheme.GlueData.{u} :=
  Scheme.Cover.relativeGlueDataOfPullbackEquations D.cover D.chart D.pair D.inclusion D.projection
    D.otherProjection D.isPullback_pair D.transition D.transition_structure ψ
    (D.pullback_transition_diagonal ψ) (D.pullback_nativeTripleTransition_cycle ψ)

/-- A unit exponent makes the scheme glued from the actual pulled-back
root charts finite étale, with the prescribed maps on those charts. -/
theorem exists_finiteEtale_glued (ψ : T ⟶ X) (hn : 0 < n) (hnUnit : IsUnit (n : Γ(X, ⊤))) :
    ∃ q : (D.gluingData ψ).glued ⟶ T, IsFiniteEtale q ∧
      ∀ i : D.cover.I₀, (D.gluingData ψ).ι i ≫ q = ((Over.pullback ψ).obj (D.chart i)).hom := by
  have hFinite : ∀ i : D.cover.I₀, IsFiniteEtale (D.projection i) := fun i ↦ by
    have h := hnUnit.map (rO (le_top : D.chartOpen i ≤ ⊤))
    have hi : IsUnit (n : Γ(X, D.chartOpen i)) := by simpa only [map_natCast] using h
    exact D.isFiniteEtale_projection i hn hi
  exact @FiniteEtale.exists_relativePullbackGlue_finiteEtale
    X T D.cover D.chart D.pair D.inclusion D.projection (fun _ ↦ rfl) D.otherProjection
    D.isPullback_pair D.transition D.transition_structure ψ
    (D.pullback_transition_diagonal ψ) (D.pullback_nativeTripleTransition_cycle ψ) hFinite

end EtaleFundamentalGroups.Kummer.AffineKummerChartData
