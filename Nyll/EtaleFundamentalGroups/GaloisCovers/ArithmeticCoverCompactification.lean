module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PerfectOpenCoverModel
public import Nyll.EtaleFundamentalGroups.GaloisCovers.CompactificationBoundary

/-! # The smooth proper pair of the selected arithmetic cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve

namespace EtaleFundamentalGroups

universe u

/-- The normalization of the prescribed proper curve is a smooth proper
geometrically integral compactification of the same arithmetic open cover. -/
theorem exists_connectedCover_geometricallyIntegral_compactification
    {k κ : Type u} [Field k] [PerfectField k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
    {C X : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (W : FiniteEtale X) [IsConnected W]
    [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (W.hom ≫ j ≫ c))] :
    ∃ (N : Scheme.{u}) (n : N ⟶ Spec (.of k)) (i : W.left ⟶ N) (d : N ⟶ C),
      IsProper n ∧ SmoothOfRelativeDimension 1 n ∧ GeometricallyIntegral n ∧ IsOpenImmersion i ∧
      IsFinite d ∧ n = d ≫ c ∧ i ≫ d = W.hom ≫ j ∧
      ∀ z : N, z ∉ Set.range i ↔ d z ∉ Set.range j := by
  let : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
  let M := literalCurveModel c
  let jM : X ⟶ M.C := j
  let : IsOpenImmersion jM := ‹IsOpenImmersion j›
  let : QuasiCompact jM := ‹QuasiCompact j›
  let : QuasiSeparated jM := ‹QuasiSeparated j›
  let : ConnectedSpace ↑(Limits.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap k κ))) (W.hom ≫ jM ≫ M.toBase)) :=
    inferInstanceAs (ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (W.hom ≫ j ≫ c)))
  let N := (connectedCoverGenericComposite W ≫ j).normalization
  let i : W.left ⟶ N := connectedCoverCompactificationInclusion j W
  let d : N ⟶ C := (connectedCoverGenericComposite W ≫ j).fromNormalization
  let n := d ≫ c
  have hp : IsProper n := connectedCoverCompactification_isProper j W c
  have hsm : SmoothOfRelativeDimension 1 n :=
    connectedCoverCompactification_smooth_of_perfectField M jM W
  have hgi : GeometricallyIntegral n :=
    connectedCoverCompactification_geometricallyIntegral_of_perfectField (L := κ) M jM W
  exact ⟨N, n, i, d, hp, hsm, hgi, connectedCoverCompactificationInclusion_isOpenImmersion j W,
    connectedCoverCompactification_isFinite j W, rfl,
    connectedCoverCompactificationInclusion_comp j W,
    fun z => not_mem_range_connectedCoverCompactificationInclusion j W z⟩

end EtaleFundamentalGroups
