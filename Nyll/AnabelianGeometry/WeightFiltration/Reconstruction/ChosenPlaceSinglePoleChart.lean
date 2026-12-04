/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryBaseChange
public import Nyll.EtaleFundamentalGroups.GaloisCovers.RelativeMarkedFibreBoundary

/-! # The single-pole chart at the chosen place -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The fully marked open chosen over the original valuation ring is the
literal pullback of its original open in the single-pole chart. -/
theorem exists_chosenMarkedOpen_singlePoleChart
    {T A : Type} [CommRing T] [CommRing A]
    (b : Spec (.of A) ⟶ Spec (.of T)) {Y U X : Scheme}
    (f : Y ⟶ Spec (.of T)) (i : U ⟶ Y) (j : X ⟶ U)
    [IsAffine U] [IsOpenImmersion i] [IsOpenImmersion j]
    {M N : Type} (m : M → (Spec (.of T) ⟶ Y)) (hm : ∀ t, m t ≫ f = 𝟙 _)
    (n : N → (Spec (.of T) ⟶ U)) (hn : ∀ t, n t ≫ i ≫ f = 𝟙 _)
    (hFull : (Set.range (j ≫ i))ᶜ = ⋃ t, Set.range (m t))
    (hChart : (Set.range j)ᶜ = ⋃ t, Set.range (n t))
    (I : (pullback f b : Scheme).IdealSheafData)
    (hI : (I.support : Set (↥(pullback f b : Scheme))) =
      ⋃ t, Set.range (baseChangeBoundarySection f b (m t) (hm t))) :
    let g := i ≫ f
    let c := pullback.snd f b
    let V := pullback b g
    let q := coefficientModelMap b f i ≫ (pullbackSymmetry b f).hom
    let O := I.supportComplement
    ∃ (a : (O : Scheme) ⟶ X) (u : (O : Scheme) ⟶ V),
      IsAffine V ∧ IsOpenImmersion u ∧
      IsPullback u a (pullback.snd b g) j ∧
      IsPullback (O.ι ≫ c) a b ((j ≫ i) ≫ f) ∧
      u ≫ q = O.ι ∧ u ≫ pullback.fst b g = O.ι ≫ c ∧
      (Set.range u)ᶜ = ⋃ t, Set.range
        (baseChangeBoundarySection g b (n t) (hn t) ≫ (pullbackSymmetry g b).hom) := by
  intro g c V q O
  let d := pullback.fst f b
  let L := pullback b ((j ≫ i) ≫ f)
  let l := coefficientModelMap b f (j ≫ i) ≫ (pullbackSymmetry b f).hom
  have hl₁ : l ≫ d = pullback.snd b ((j ≫ i) ≫ f) ≫ (j ≫ i) := by
    calc
      _ = coefficientModelMap b f (j ≫ i) ≫ ((pullbackSymmetry b f).hom ≫ d) :=
        Category.assoc (coefficientModelMap b f (j ≫ i)) (pullbackSymmetry b f).hom d
      _ = coefficientModelMap b f (j ≫ i) ≫ pullback.snd b f :=
        congrArg (fun h : pullback b f ⟶ Y => coefficientModelMap b f (j ≫ i) ≫ h)
          (pullbackSymmetry_hom_comp_fst b f)
      _ = _ := pullback.lift_snd _ _ _
  have hl₂ : l ≫ c = pullback.fst b ((j ≫ i) ≫ f) := by
    calc
      _ = coefficientModelMap b f (j ≫ i) ≫ ((pullbackSymmetry b f).hom ≫ c) :=
        Category.assoc (coefficientModelMap b f (j ≫ i)) (pullbackSymmetry b f).hom c
      _ = coefficientModelMap b f (j ≫ i) ≫ pullback.fst b f :=
        congrArg (fun h : pullback b f ⟶ Spec (.of A) => coefficientModelMap b f (j ≫ i) ≫ h)
          (pullbackSymmetry_hom_comp_snd b f)
      _ = _ := pullback.lift_fst _ _ _
  have hl := relativeFibreOpen_isPullback_of_projections f (j ≫ i) b l hl₁ hl₂
  let _ : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    hl.flip inferInstance
  have hSupport : (I.support : Set (↥(pullback f b : Scheme))) = d ⁻¹' (Set.range (j ≫ i))ᶜ := by
    rw [hI, hFull, Set.preimage_iUnion]
    exact congrArg (fun F : M → Set (↥(pullback f b : Scheme)) => ⋃ t, F t)
      (funext fun t => baseChangeBoundarySection_range f b (m t) (hm t))
  have hRange : Set.range O.ι = Set.range l := by
    rw [Scheme.Opens.range_ι, relativeFibreOpen_range_of_projections f (j ≫ i) b l hl₁ hl₂]
    change (I.support : Set (↥(pullback f b : Scheme)))ᶜ = _
    rw [hSupport, Set.preimage_compl, compl_compl]
  let J : (O : Scheme) ≅ L := IsOpenImmersion.isoOfRangeEq O.ι l hRange
  have hJ : J.hom ≫ l = O.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let a := J.hom ≫ pullback.snd b ((j ≫ i) ≫ f)
  have ha : O.ι ≫ d = a ≫ (j ≫ i) := by
    rw [← hJ, Category.assoc, hl₁]
    exact (Category.assoc _ _ _).symm
  have hId : IsPullback O.ι J.hom (𝟙 _) l :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, hJ]⟩
  have hProper : IsPullback O.ι a d (j ≫ i) := hId.paste_vert hl
  have hO : IsPullback (O.ι ≫ c) a b ((j ≫ i) ≫ f) :=
    hProper.paste_horiz (IsPullback.of_hasPullback f b).flip
  have hq₁ : q ≫ d = pullback.snd b g ≫ i := by
    change (_ ≫ (pullbackSymmetry b f).hom) ≫ pullback.fst f b = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  have hq₂ : q ≫ c = pullback.fst b g := by
    change (_ ≫ (pullbackSymmetry b f).hom) ≫ pullback.snd f b = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have hq := relativeFibreOpen_isPullback_of_projections f i b q hq₁ hq₂
  have hComm : (O.ι ≫ c) ≫ b = (a ≫ j) ≫ g := by
    have hBase : d ≫ f = c ≫ b := pullback.condition
    calc
      _ = O.ι ≫ (c ≫ b) := Category.assoc O.ι c b
      _ = O.ι ≫ (d ≫ f) := congrArg (fun h : pullback f b ⟶ Spec (.of T) => O.ι ≫ h) hBase.symm
      _ = (O.ι ≫ d) ≫ f := (Category.assoc O.ι d f).symm
      _ = _ := by rw [ha]; simp only [g, Category.assoc]
  let u : (O : Scheme) ⟶ V := pullback.lift (O.ι ≫ c) (a ≫ j) hComm
  have hu₁ : u ≫ pullback.snd b g = a ≫ j := pullback.lift_snd _ _ _
  have hu₂ : u ≫ pullback.fst b g = O.ι ≫ c := pullback.lift_fst _ _ _
  have hInclusion : u ≫ q = O.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, hq₁, ← Category.assoc, hu₁, Category.assoc, ha]
    · rw [Category.assoc, hq₂, hu₂]
  have hU : IsPullback u a (pullback.snd b g) j := by
    exact IsPullback.of_right (hInclusion.symm ▸ hProper) hu₁ hq
  have hUOpen : IsOpenImmersion u :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hU.flip inferInstance
  have hURange : Set.range u = (pullback.snd b g) ⁻¹' Set.range j := by
    rw [← Scheme.Pullback.range_fst (pullback.snd b g) j, ← hU.isoPullback_hom_fst]
    exact Function.Surjective.range_comp hU.isoPullback.hom.homeomorph.surjective _
  have hLabelRange (t : N) : Set.range
      (baseChangeBoundarySection g b (n t) (hn t) ≫ (pullbackSymmetry g b).hom) =
        (pullback.snd b g) ⁻¹' Set.range (n t) := by
    let e := (pullbackSymmetry g b).hom
    change Set.range (e ∘ baseChangeBoundarySection g b (n t) (hn t)) = _
    rw [Set.range_comp, baseChangeBoundarySection_range]
    have he : e ≫ pullback.snd b g = pullback.fst g b := pullbackSymmetry_hom_comp_snd _ _
    rw [← he]
    change e '' (e ⁻¹' (pullback.snd b g) ⁻¹' Set.range (n t)) = _
    exact Set.image_preimage_eq _ e.homeomorph.surjective
  refine ⟨a, u, inferInstanceAs (IsAffine (pullback b (i ≫ f))),
    hUOpen, hU, hO, hInclusion, hu₂, ?_⟩
  rw [hURange, ← Set.preimage_compl, hChart, Set.preimage_iUnion]
  exact congrArg (fun F : N → Set (↥V) => ⋃ t, F t) (funext fun t => (hLabelRange t).symm)

end AnabelianGeometry.WeightFiltration
