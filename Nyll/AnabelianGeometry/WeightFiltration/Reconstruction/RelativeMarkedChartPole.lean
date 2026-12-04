/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryBaseChange

/-! # Actual marked chart poles after base change -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AnabelianGeometry.WeightFiltration

/-- A literal Cartesian chart omits the same pole after scalar change.
The two equations specify the pole section in either pullback order. -/
theorem markedChart_complement_eq_actualPole_of_pullback
    {B B' C C' U U' : Scheme} (f : C ⟶ B) (b : B' ⟶ B)
    (p : C' ⟶ C) (d : C' ⟶ B') (hC : IsPullback p d f b)
    (q : U ⟶ C) (q' : U' ⟶ C') (a : U' ⟶ U) (hQ : IsPullback q' a p q)
    (m : B ⟶ C) (hm : m ≫ f = 𝟙 _)
    (m' : B' ⟶ C') (hm₁ : m' ≫ p = b ≫ m) (hm₂ : m' ≫ d = 𝟙 _)
    (hPole : (Set.range q)ᶜ = Set.range m) :
    (Set.range q')ᶜ = Set.range m' := by
  have hRange {V W : Scheme} (v : V ⟶ C) (w : W ⟶ C') (l : W ⟶ V)
      (h : IsPullback w l p v) : Set.range w = p ⁻¹' Set.range v := by
    rw [← Scheme.Pullback.range_fst p v, ← h.isoPullback_hom_fst]
    exact Function.Surjective.range_comp h.isoPullback.hom.homeomorph.surjective _
  have hM : IsPullback (m' ≫ d) b b (m ≫ f) := by
    rw [hm₂, hm]
    exact IsPullback.of_id_fst
  have hM' : IsPullback m' b p m := hM.of_right hm₁ hC.flip
  rw [hRange q q' a hQ, ← Set.preimage_compl, hPole, hRange m m' b hM']

end AnabelianGeometry.WeightFiltration
