/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceMarkedResidueSections
public import Nyll.SchemeTheory.Morphisms.ConstantTwistTower

/-! # The native valuation and residue models in the coefficient tower -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- The original iterated models and the direct scalar models have canonical
isomorphisms which preserve every marked section and commute with the actual
closed-fibre projection. -/
theorem exists_markedScalarTowerNativeModelIsos
    {B S A Q X : Scheme} (c : X ⟶ B) (s : S ⟶ B) (a : A ⟶ S) (q : Q ⟶ A)
    (a₀ : A ⟶ B) (q₀ : Q ⟶ B) (ha₀ : a ≫ s = a₀) (hq₀ : q ≫ a₀ = q₀)
    {M : Type} (m : M → (B ⟶ X)) (hm : ∀ j, m j ≫ c = 𝟙 _) :
    let cS := pullback.snd c s
    let cA := pullback.snd cS a
    let AS := pullback cS a
    let QS := pullback q cA
    let XA := pullback c a₀
    let XQ := pullback c q₀
    let mS (j : M) := baseChangeBoundarySection c s (m j) (hm j)
    let hmS (j : M) : mS j ≫ cS = 𝟙 _ := baseChangeBoundarySection_snd c s (m j) (hm j)
    let mA (j : M) := baseChangeBoundarySection cS a (mS j) (hmS j)
    let hmA (j : M) : mA j ≫ cA = 𝟙 _ := baseChangeBoundarySection_snd cS a (mS j) (hmS j)
    let mQ (j : M) := chosenPlaceResidueSection q cA (mA j) (hmA j)
    ∃ (EA : AS ≅ XA) (EQ : QS ≅ XQ),
      EA.hom ≫ pullback.snd c a₀ = cA ∧
      EQ.hom ≫ pullback.snd c q₀ = pullback.fst q cA ∧
      (∀ j, mA j ≫ EA.hom = baseChangeBoundarySection c a₀ (m j) (hm j)) ∧
      (∀ j, mQ j ≫ EQ.hom = baseChangeBoundarySection c q₀ (m j) (hm j)) ∧
      ∀ θ : XQ ⟶ XA,
        θ ≫ pullback.fst c a₀ = pullback.fst c q₀ →
        θ ≫ pullback.snd c a₀ = pullback.snd c q₀ ≫ q →
        EQ.hom ≫ θ = pullback.snd q cA ≫ EA.hom := by
  intro cS cA AS QS XA XQ mS hmS mA hmA mQ
  let EA : AS ≅ XA := pullbackLeftPullbackSndIso c s a ≪≫ pullback.congrHom rfl ha₀
  have hComp : (q ≫ a) ≫ s = q₀ := (Category.assoc _ _ _).trans
    ((congrArg (fun f => q ≫ f) ha₀).trans hq₀)
  let EQ : QS ≅ XQ := pullbackSymmetry q cA ≪≫
    pullbackLeftPullbackSndIso cS a q ≪≫ pullbackLeftPullbackSndIso c s (q ≫ a) ≪≫
      pullback.congrHom rfl hComp
  have hEA₁ : EA.hom ≫ pullback.fst c a₀ = pullback.fst cS a ≫ pullback.fst c s := by
    simp only [EA, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
      pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
    rfl
  have hEA₂ : EA.hom ≫ pullback.snd c a₀ = cA := by
    simp only [EA, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
      pullback.lift_snd, Category.comp_id, pullbackLeftPullbackSndIso_hom_snd, cA, cS]
  have hEQ₁ : EQ.hom ≫ pullback.fst c q₀ =
      pullback.snd q cA ≫ pullback.fst cS a ≫ pullback.fst c s := by
    simp only [EQ, cS, cA, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
      pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
    simp only [pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackSymmetry_hom_comp_fst_assoc]
  have hEQ₂ : EQ.hom ≫ pullback.snd c q₀ = pullback.fst q cA := by
    simp only [EQ, cS, cA, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
      pullback.lift_snd, Category.comp_id, pullbackLeftPullbackSndIso_hom_snd,
      pullbackSymmetry_hom_comp_snd]
  have hMarksA (j : M) : mA j ≫ EA.hom = baseChangeBoundarySection c a₀ (m j) (hm j) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hEA₁, ← Category.assoc, baseChangeBoundarySection_fst, Category.assoc,
        baseChangeBoundarySection_fst, ← Category.assoc, ha₀, baseChangeBoundarySection_fst]
    · rw [Category.assoc, hEA₂, hmA, baseChangeBoundarySection_snd]
  have hMarksQ (j : M) : mQ j ≫ EQ.hom = baseChangeBoundarySection c q₀ (m j) (hm j) := by
    have hProjections := chosenPlaceResidueSection_projections q cA (mA j) (hmA j)
    have hFst : mQ j ≫ pullback.fst q cA = 𝟙 _ := hProjections.1
    have hSnd : mQ j ≫ pullback.snd q cA = q ≫ mA j := hProjections.2.1
    apply pullback.hom_ext
    · calc
        (mQ j ≫ EQ.hom) ≫ pullback.fst c q₀ =
            (mQ j ≫ pullback.snd q cA) ≫ EA.hom ≫ pullback.fst c a₀ := by
          rw [Category.assoc, hEQ₁, Category.assoc, hEA₁]
        _ = q ≫ (mA j ≫ EA.hom) ≫ pullback.fst c a₀ := by
          rw [hSnd, Category.assoc, Category.assoc]
        _ = _ := by
          rw [hMarksA, baseChangeBoundarySection_fst, ← Category.assoc, hq₀,
            baseChangeBoundarySection_fst]
    · rw [Category.assoc, hEQ₂, hFst, baseChangeBoundarySection_snd]
  refine ⟨EA, EQ, hEA₂, hEQ₂, hMarksA, hMarksQ, fun θ hθ₁ hθ₂ => ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, hθ₁, hEQ₁, Category.assoc, hEA₁]
  · rw [Category.assoc, hθ₂, ← Category.assoc, hEQ₂, Category.assoc, hEA₂, pullback.condition]

end AnabelianGeometry.WeightFiltration
