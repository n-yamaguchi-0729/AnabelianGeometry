/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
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

private theorem literalSplitOpen_range
    {S B C X : Scheme} (b : B ⟶ S) (c : C ⟶ S) (j : X ⟶ C) :
    Set.range (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom) =
      (pullback.fst c b) ⁻¹' Set.range j := by
  let h := coefficientBaseChange_isPullback b c j
  have h₀ : Set.range (coefficientModelMap b c j) =
      (pullback.snd b c) ⁻¹' Set.range j := by
    have hFst : h.isoPullback.hom ≫ pullback.fst (pullback.snd b c) j =
        coefficientModelMap b c j := h.isoPullback_hom_fst
    rw [← hFst]
    change Set.range (pullback.fst (pullback.snd b c) j ∘ h.isoPullback.hom) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ,
      Scheme.Pullback.range_fst]
  change Set.range ((pullbackSymmetry b c).hom ∘ coefficientModelMap b c j) = _
  rw [Set.range_comp, h₀]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change ((pullbackSymmetry b c).hom ≫ pullback.fst c b) w ∈ Set.range j
    rw [pullbackSymmetry_hom_comp_fst]
    exact hw
  · intro hz
    obtain ⟨w, rfl⟩ := (pullbackSymmetry b c).hom.surjective z
    refine ⟨w, ?_, rfl⟩
    change ((pullbackSymmetry b c).hom ≫ pullback.fst c b) w ∈ Set.range j at hz
    rw [pullbackSymmetry_hom_comp_fst] at hz
    exact hz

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
  rw [literalSplitOpen_range, ← Set.preimage_compl, hX, Set.preimage_iUnion]
  exact congrArg (fun Q : I → Set (pullback c b : Scheme) => ⋃ i, Q i)
    (funext fun i => (baseChangeBoundarySection_range c b (s i) (hs i)).symm)

end AnabelianGeometry.WeightFiltration
