/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerChartGluing

/-! # Kummer covers of invertible sheaves with a power trivialization -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace EtaleFundamentalGroups.Kummer.AffineKummerChartData

universe u

variable {X T : Scheme.{u}} [X.IsSeparated] {n : ℕ} (D : AffineKummerChartData X n)

/-- A power trivialization of an invertible sheaf gives a finite étale
scheme from its actual root charts, compatible with a prescribed base change. -/
theorem exists_finiteEtale_glued_of_tensorPowIso {L : X.Modules} (hL : IsInvertible L)
    (α : L.tensorPow n ≅ 𝟙_ X.Modules) (ψ : T ⟶ X) (hn : 0 < n) (hnUnit : IsUnit (n : Γ(X, ⊤))) :
    ∃ (D : AffineKummerChartData X n) (s : ∀ i : X, Γ(L, D.chartOpen i))
      (q : (D.gluingData ψ).glued ⟶ T),
      (∀ i : X, IsFrameOn (s i) (D.chartOpen i)) ∧
      (∀ i : X, (D.radicand i : Γ(X, D.chartOpen i)) =
        ofUnitSection (D.chartOpen i) (α.hom.app (D.chartOpen i) (tensorPowSection (s i) n))) ∧
      (∀ i j : X,
        L.presheaf.map (homOfLE (inf_le_right : D.overlapOpen i j ≤ D.chartOpen j)).op (s j) =
          D.cocycle.u i j •
            L.presheaf.map (homOfLE (inf_le_left : D.overlapOpen i j ≤ D.chartOpen i)).op (s i)) ∧
      IsFiniteEtale q ∧ ∀ i : D.cover.I₀,
        (D.gluingData ψ).ι i ≫ q = ((Over.pullback ψ).obj (D.chart i)).hom := by
  obtain ⟨U, s, c, a, hmem, hs, ha, hc, hrel⟩ := exists_affineKummerFrameData hL n α
  let D : AffineKummerChartData X n := ⟨U, hmem, a, c, hrel⟩
  obtain ⟨q, hq, hchart⟩ := D.exists_finiteEtale_glued ψ hn hnUnit
  exact ⟨D, s, q, hs, ha, hc, hq, hchart⟩

end EtaleFundamentalGroups.Kummer.AffineKummerChartData
