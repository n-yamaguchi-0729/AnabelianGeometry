/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedOpenRelativeCoefficient
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryBaseChange

/-! # Boundary sections of the descended marked open -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The descended open used by the generic inertia comparison omits exactly
the pullbacks of the original split boundary sections. -/
theorem splitBoundary_relativeMarkedOpen
    {B C S : Scheme} (c : C ⟶ B) (b : S ⟶ B)
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    {T : Type} (m : T → (B ⟶ C)) (hm : ∀ j, m j ≫ c = 𝟙 _)
    (hI : (I.support : Set C) = ⋃ j, Set.range (m j))
    (hDisj : ∀ j k, j ≠ k → Disjoint (Set.range (m j)) (Set.range (m k))) :
    let f := I.supportComplement.ι ≫ c
    let a := pullback.fst c b
    let d := pullback.snd c b
    let i := (pullbackSymmetry f b).hom ≫ coefficientModelMap b c I.supportComplement.ι ≫
      (pullbackSymmetry b c).hom
    let J := I.comap a
    let m' (k : T) := baseChangeBoundarySection c b (m k) (hm k)
    IsOpenImmersion i ∧
      i ≫ d = pullback.snd f b ∧
      IsFiniteEtale (J.subschemeι ≫ d) ∧
      (Set.range i)ᶜ = ⋃ j, Set.range (m' j) ∧
      (∀ j k, j ≠ k → Disjoint (Set.range (m' j)) (Set.range (m' k))) := by
  intro f a d i J m'
  let O := I.supportComplement
  let q := coefficientModelMap b c O.ι ≫ (pullbackSymmetry b c).hom
  have hq₁ : q ≫ a = pullback.snd b f ≫ O.ι := by
    change (coefficientModelMap b c O.ι ≫ (pullbackSymmetry b c).hom) ≫
      pullback.fst c b = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  have hq₂ : q ≫ d = pullback.fst b f := by
    change (coefficientModelMap b c O.ι ≫ (pullbackSymmetry b c).hom) ≫
      pullback.snd c b = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have hPB := relativeFibreOpen_isPullback_of_projections c O.ι b q hq₁ hq₂
  let _ : IsOpenImmersion q := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    hPB.flip inferInstance
  have hi : i = (pullbackSymmetry f b).hom ≫ q := rfl
  have hi₁ : i ≫ d = pullback.snd f b := by
    rw [hi, Category.assoc, hq₂, pullbackSymmetry_hom_comp_fst]
  have hRange : Set.range i = (J.support : Set (↥(pullback c b : Scheme)))ᶜ := by
    rw [hi, show Set.range ((pullbackSymmetry f b).hom ≫ q) = Set.range q from
      Function.Surjective.range_comp (pullbackSymmetry f b).hom.homeomorph.surjective q]
    rw [relativeFibreOpen_range_of_projections c O.ι b q hq₁ hq₂, Scheme.Opens.range_ι]
    change (a ⁻¹ᵁ I.supportComplement : Set (↥(pullback c b : Scheme))) = _
    rw [← I.supportComplement_comap a]
    rfl
  have hInj (z : B) : Function.Injective (fun k => m k z) := by
    intro j k hjk
    by_contra hne
    exact Set.disjoint_left.mp (hDisj j k hne) (Set.mem_range_self z) ⟨z, hjk.symm⟩
  obtain ⟨hFin, hMarks⟩ := splitBoundary_comap c b I m hm hI
  refine ⟨?_, hi₁, hFin, ?_, disjoint_baseChangeBoundarySections c b m hm hInj⟩
  · rw [hi]
    infer_instance
  · rw [hRange, compl_compl]
    exact hMarks

end AnabelianGeometry.WeightFiltration
