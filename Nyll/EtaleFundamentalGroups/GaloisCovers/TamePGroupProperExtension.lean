/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.TamePGroupCompactificationEtale

/-!
# The original characteristic-primary tame cover comes from the proper curve

The exact boundary equality makes the constructed compactification square a pullback by the
existing open-immersion criterion. Hence its finite etale cover restricts to the original
cover, as an object of the actual finite etale category. This retains the cover needed for
character descent rather than merely producing an unrelated unramified field extension.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicCurve

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Every actual tame Galois p-group cover in characteristic p is the
restriction of a finite etale cover of the original proper curve. -/
theorem exists_proper_finiteEtale_extension_of_isTame_isPGroup
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (W : FiniteEtale X) [IsGalois W] (htame : Tame.IsTame M.toBase j W)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hP : IsPGroup p (Aut W)) :
    ∃ V : FiniteEtale M.C, Nonempty ((FiniteEtale.pullback j).obj V ≅ W) := by
  have hIntegral : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let cW : W.left ⟶ Spec (.of K) := W.hom ≫ j ≫ M.toBase
  let : Algebra K W.left.functionField := (baseToFunctionField cW).toAlgebra
  obtain ⟨N, d, k, _, hfinite, hk, hsquare, hb⟩ :=
    exists_etale_compactification_of_isTame_isPGroup M j W htame p hP
  have : IsFiniteEtale d := hfinite
  have : IsOpenImmersion k := hk
  have hrange : d ⁻¹ᵁ j.opensRange = k.opensRange := by
    ext y
    change d y ∈ Set.range j ↔ y ∈ Set.range k
    constructor
    · intro hy
      by_contra hnot
      exact (hb y).mp hnot hy
    · intro hy
      by_contra hnot
      exact (hb y).mpr hnot hy
  have H : IsPullback W.hom k j d :=
    IsOpenImmersion.isPullback W.hom k j d hsquare hrange
  let e : W.left ≅ pullback d j := H.flip.isoPullback
  have he : e.hom ≫ pullback.snd d j = W.hom := H.flip.isoPullback_hom_snd
  let V : FiniteEtale M.C := FiniteEtale.mk d
  exact ⟨V, ⟨MorphismProperty.Over.isoMk e.symm ((Iso.inv_comp_eq e).mpr he.symm)⟩⟩

end EtaleFundamentalGroups
