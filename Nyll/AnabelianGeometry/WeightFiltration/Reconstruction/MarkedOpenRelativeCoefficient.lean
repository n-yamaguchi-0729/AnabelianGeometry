/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryBaseChange
public import Nyll.SchemeTheory.Divisors.LocalComplement
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeCoefficientSpecialization

/-! # Coefficient automorphisms of the marked open of a relative curve -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The open complement of the pulled-back ideal is the base change of the
original open, with both original projections retained. -/
theorem exists_markedOpen_baseChangeIso
    {B X S : Scheme} (c : X ⟶ B) (b : S ⟶ B) (I : X.IdealSheafData) :
    let O := I.supportComplement
    let _C := pullback c b
    let a := pullback.fst c b
    let Q := (I.comap a).supportComplement
    ∃ e : pullback b (O.ι ≫ c) ≅ (Q : Scheme),
      (e.hom ≫ Q.ι) ≫ a = pullback.snd b (O.ι ≫ c) ≫ O.ι ∧
      (e.hom ≫ Q.ι) ≫ pullback.snd c b = pullback.fst b (O.ι ≫ c) := by
  intro O C a Q
  let l := coefficientModelMap b c O.ι
  let j := l ≫ (pullbackSymmetry b c).hom
  have h₁ : j ≫ a = pullback.snd b (O.ι ≫ c) ≫ O.ι := by
    change (l ≫ (pullbackSymmetry b c).hom) ≫ pullback.fst c b = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  have h₂ : j ≫ pullback.snd c b = pullback.fst b (O.ι ≫ c) := by
    change (l ≫ (pullbackSymmetry b c).hom) ≫ pullback.snd c b = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have hp := relativeFibreOpen_isPullback_of_projections c O.ι b j h₁ h₂
  let _ : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp.flip
    (inferInstance : IsOpenImmersion O.ι)
  have hRange : Set.range j = Set.range Q.ι := by
    rw [relativeFibreOpen_range_of_projections c O.ι b j h₁ h₂, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    exact congrArg (fun W : C.Opens => (W : Set C)) (I.supportComplement_comap a).symm
  let e := IsOpenImmersion.isoOfRangeEq j Q.ι hRange
  have he : e.hom ≫ Q.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac j Q.ι hRange
  exact ⟨e, (congrArg (· ≫ a) he).trans h₁, (congrArg (· ≫ pullback.snd c b) he).trans h₂⟩

/-- The coefficient automorphism of the original relative proper model
restricts to its marked open and commutes with the original projections. -/
theorem exists_markedOpen_relativeCoefficientIso
    {B X S : Scheme} (c : X ⟶ B) (b : S ⟶ B) (I : X.IdealSheafData)
    (σ : S ≅ S) (hσ : σ.hom ≫ b = b) :
    let O := I.supportComplement
    let C := pullback c b
    let a := pullback.fst c b
    let d := pullback.snd c b
    let Q := (I.comap a).supportComplement
    ∃ (F : C ≅ C) (f : (Q : Scheme) ≅ Q)
      (e : pullback b (O.ι ≫ c) ≅ (Q : Scheme)),
      F.hom ≫ a = a ∧ F.hom ≫ d = d ≫ σ.hom ∧
      f.hom ≫ Q.ι = Q.ι ≫ F.hom ∧
      (relativeCoefficientIso b (O.ι ≫ c) σ hσ).hom ≫ e.hom = e.hom ≫ f.hom ∧
      (e.hom ≫ Q.ι) ≫ a = pullback.snd b (O.ι ≫ c) ≫ O.ι ∧
      (e.hom ≫ Q.ι) ≫ d = pullback.fst b (O.ι ≫ c) := by
  intro O C a d Q
  obtain ⟨e, h₁, h₂⟩ := exists_markedOpen_baseChangeIso c b I
  let k := pullbackSymmetry c b
  let θ := relativeCoefficientIso b c σ hσ
  let θ₀ := relativeCoefficientIso b (O.ι ≫ c) σ hσ
  let F := k ≪≫ θ ≪≫ k.symm
  let f := e.symm ≪≫ θ₀ ≪≫ e
  have hka : k.inv ≫ a = pullback.snd b c := pullbackSymmetry_inv_comp_fst _ _
  have hkd : k.inv ≫ d = pullback.fst b c := pullbackSymmetry_inv_comp_snd _ _
  have ha : F.hom ≫ a = a := by
    change (k.hom ≫ θ.hom ≫ k.inv) ≫ a = a
    rw [Category.assoc, Category.assoc, hka, relativeCoefficientIso_hom_snd]
    exact pullbackSymmetry_hom_comp_snd _ _
  have hd : F.hom ≫ d = d ≫ σ.hom := by
    change (k.hom ≫ θ.hom ≫ k.inv) ≫ d = d ≫ σ.hom
    rw [Category.assoc, Category.assoc, hkd, relativeCoefficientIso_hom_fst, ← Category.assoc]
    exact congrArg (· ≫ σ.hom) (pullbackSymmetry_hom_comp_fst _ _)
  have he : θ₀.hom ≫ e.hom = e.hom ≫ f.hom := by
    change _ = e.hom ≫ e.inv ≫ θ₀.hom ≫ e.hom
    rw [Iso.hom_inv_id_assoc]
  refine ⟨F, f, e, ha, hd, ?_, he, h₁, h₂⟩
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, ← he, Category.assoc]
  apply pullback.hom_ext
  · rw [Category.assoc θ₀.hom, h₁, ← Category.assoc, relativeCoefficientIso_hom_snd]
    rw [Category.assoc e.hom, Category.assoc Q.ι, ha, ← Category.assoc, h₁]
  · rw [Category.assoc θ₀.hom, h₂, relativeCoefficientIso_hom_fst]
    rw [Category.assoc e.hom, Category.assoc Q.ι, hd, ← Category.assoc, ← Category.assoc, h₂]
/-- The marked open of the actual relative proper model is cartesian over
the original open, with the coefficient actions on the same two maps. -/
theorem exists_markedOpen_relativeCoefficientPullback
    {B X S : Scheme} (c : X ⟶ B) (b : S ⟶ B) (I : X.IdealSheafData)
    (σ : S ≅ S) (hσ : σ.hom ≫ b = b) :
    let O := I.supportComplement
    let C := Limits.pullback c b
    let u := Limits.pullback.fst c b
    let v := Limits.pullback.snd c b
    let Q := (I.comap u).supportComplement
    let d := Q.ι ≫ v
    ∃ (F : C ≅ C) (f : (Q : Scheme) ≅ Q) (a : (Q : Scheme) ⟶ (O : Scheme)),
      IsPullback d a b (O.ι ≫ c) ∧
      F.hom ≫ u = u ∧ F.hom ≫ v = v ≫ σ.hom ∧
      f.hom ≫ Q.ι = Q.ι ≫ F.hom ∧
      a ≫ O.ι = Q.ι ≫ u ∧ f.hom ≫ a = a ∧ f.hom ≫ d = d ≫ σ.hom := by
  intro O C u v Q d
  obtain ⟨F, f, e, hFu, hFv, hf, he, h₁, h₂⟩ :=
    exists_markedOpen_relativeCoefficientIso c b I σ hσ
  let a := e.inv ≫ Limits.pullback.snd b (O.ι ≫ c)
  let θ := relativeCoefficientIso b (O.ι ≫ c) σ hσ
  have ha : e.hom ≫ a = Limits.pullback.snd b (O.ι ≫ c) :=
    Iso.hom_inv_id_assoc e _
  have hd : e.hom ≫ d = Limits.pullback.fst b (O.ι ≫ c) :=
    (Category.assoc e.hom Q.ι v).symm.trans h₂
  have hPB : IsPullback d a b (O.ι ≫ c) := by
    have hcomm : d ≫ b = a ≫ O.ι ≫ c := by
      apply (cancel_epi e.hom).mp
      rw [← Category.assoc, hd, ← Category.assoc, ha, Limits.pullback.condition]
    have hfst : e.inv ≫ Limits.pullback.fst b (O.ι ≫ c) = d := by
      rw [← hd, Iso.inv_hom_id_assoc]
    exact IsPullback.of_iso_pullback ⟨hcomm⟩ e.symm hfst rfl
  refine ⟨F, f, a, hPB, hFu, hFv, hf, ?_, ?_, ?_⟩
  · apply (cancel_epi e.hom).mp
    rw [← Category.assoc, ha, ← Category.assoc, h₁]
  · apply (cancel_epi e.hom).mp
    rw [← Category.assoc, ← he, Category.assoc, ha, relativeCoefficientIso_hom_snd]
  · change f.hom ≫ Q.ι ≫ v = (Q.ι ≫ v) ≫ σ.hom
    rw [← Category.assoc, hf, Category.assoc, hFv, ← Category.assoc]


end AnabelianGeometry.WeightFiltration
