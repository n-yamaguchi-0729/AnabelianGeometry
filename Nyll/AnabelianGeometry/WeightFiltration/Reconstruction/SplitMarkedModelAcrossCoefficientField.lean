/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteGaloisSplitGeometricBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryBaseChange

/-! # The literal split open after coefficient base change -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The literal open pullback has exactly the base-changed split boundary.
Its structural map gives the Cartesian comparison with the original open. -/
theorem literalSplitOpen_baseChange
    {S B C X : Scheme} (b : B ⟶ S) (c : C ⟶ S) (j : X ⟶ C)
    [IsOpenImmersion j] {I : Type} (s : I → (S ⟶ C)) (hs : ∀ i, s i ≫ c = 𝟙 _)
    (hX : (Set.range j)ᶜ = ⋃ i, Set.range (s i)) :
    let c' := pullback.snd c b
    let j' := coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom
    IsOpenImmersion j' ∧
      IsPullback (j' ≫ c') (pullback.snd b (j ≫ c)) b (j ≫ c) ∧
      (Set.range j')ᶜ = ⋃ i, Set.range (baseChangeBoundarySection c b (s i) (hs i)) := by
  intro c' j'
  let h := coefficientBaseChange_isPullback b c j
  let : IsOpenImmersion (coefficientModelMap b c j) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip inferInstance
  let : IsOpenImmersion j' :=
    IsOpenImmersion.comp (f := coefficientModelMap b c j) (g := (pullbackSymmetry b c).hom)
  have hb : j' ≫ c' = pullback.fst b (j ≫ c) := by
    change (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom) ≫ pullback.snd c b = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  refine ⟨inferInstance, hb ▸ IsPullback.of_hasPullback b (j ≫ c), ?_⟩
  rw [geometricBoundary_range_projection, ← Set.preimage_compl, hX, Set.preimage_iUnion]
  exact congrArg (fun Q : I → Set (pullback c b : Scheme) => ⋃ i, Q i)
    (funext fun i => (baseChangeBoundarySection_range c b (s i) (hs i)).symm)

end AnabelianGeometry.WeightFiltration
