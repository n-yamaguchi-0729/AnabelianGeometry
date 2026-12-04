/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.PerfectOpenCoverModel

/-!
# The actual normalization compactification is a smooth proper curve model

The comparison is over the original base curve. It identifies the chosen smooth proper
function-field model with the actual normalization containing the original open cover, over
any perfect base field.
-/

@[expose] public section

universe uGeom uField₁

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The actual proper normalization has a smooth proper curve-model
identification over the original base, not just a function-field equivalence. -/
theorem exists_curveModel_iso_open_cover_normalization_of_perfectField
    {K : Type uGeom} {F : Type uField₁} [Field K] [PerfectField K]
    [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme.{uGeom}}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (W : FiniteEtale X) [IsConnected W] :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let cW : W.left ⟶ Spec (.of K) := W.hom ≫ j ≫ M.toBase
    let : Algebra K W.left.functionField := (baseToFunctionField cW).toAlgebra
    ∃ (N : CurveModel K W.left.functionField) (d : N.C ⟶ M.C),
      d ≫ M.toBase = N.toBase ∧ IsFinite d ∧
      ∃ e : (FiniteEtale.connectedCoverGenericComposite W ≫ j).normalization ≅ N.C,
        e.hom ≫ d = (FiniteEtale.connectedCoverGenericComposite W ≫ j).fromNormalization := by
  intro hIntegral cW algW
  obtain ⟨N, d, hd, hfinite, e, he, _⟩ :=
    exists_curveModel_iso_open_cover_normalization_with_generic_of_perfectField M j W
  exact ⟨N, d, hd, hfinite, e, he⟩

end EtaleFundamentalGroups
