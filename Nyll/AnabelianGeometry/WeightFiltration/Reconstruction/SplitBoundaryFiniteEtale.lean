/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.ProperFiniteProjectiveCover

/-! # The finite étale union of disjoint sections -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AnabelianGeometry.WeightFiltration

/-- The finite set of disjoint sections is a closed boundary scheme, finite
étale over the base. Its components are the specified original sections. -/
theorem splitBoundary_isClosedImmersion_isFiniteEtale
    {X B : Scheme} (f : X ⟶ B) [IsSeparated f]
    {ι : Type} [Finite ι] (s : ι → (B ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 B)
    (hinj : ∀ z : B, Function.Injective (fun i => s i z)) :
    IsClosedImmersion (Sigma.desc s) ∧ IsFiniteEtale (Sigma.desc s ≫ f) := by
  let Y : ι → Scheme := fun _ => B
  have hsec (i : ι) (x : B) : f (s i x) = x :=
    congrArg (fun m : B ⟶ B => m x) (hs i)
  let s' := Sigma.desc s
  have hcomp (i : ι) : Sigma.ι Y i ≫ s' = s i := Sigma.ι_comp_desc _ i
  let : ∀ i, IsClosedImmersion (s i) := fun i => by
    have : IsClosedImmersion (s i ≫ f) := by rw [hs i]; infer_instance
    exact IsClosedImmersion.of_comp (s i) f
  let : ∀ i, IsProper (s i) := fun _ => inferInstance
  let : IsProper s' := IsProper.sigmaDesc_of_finite s
  have hstalk : SurjectiveOnStalks s' :=
    IsZariskiLocalAtSource.sigmaDesc fun i => (inferInstance : SurjectiveOnStalks (s i))
  refine ⟨{ toSurjectiveOnStalks := hstalk, isClosedEmbedding := ?_ }, ?_⟩
  · refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      s'.continuous ?_ s'.isClosedMap
    intro x y hxy
    obtain ⟨⟨i, a⟩, rfl⟩ := (sigmaMk Y).surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := (sigmaMk Y).surjective y
    rw [sigmaMk_mk, sigmaMk_mk] at hxy ⊢
    have hval (k : ι) (z : B) : s' (Sigma.ι Y k z) = s k z :=
      congrArg (fun m : B ⟶ X => m z) (hcomp k)
    have he := (hval i a).symm.trans (hxy.trans (hval j b))
    have hab : a = b := (hsec i a).symm.trans ((congrArg f he).trans (hsec j b))
    subst b
    exact congrArg (fun k => Sigma.ι Y k a) (hinj a he)
  · let fold := Sigma.desc (fun _ : ι => 𝟙 B)
    have hfold : s' ≫ f = fold := by
      apply Sigma.hom_ext
      intro i
      rw [← Category.assoc, hcomp, hs]
      exact (Sigma.ι_comp_desc (fun _ : ι => 𝟙 B) i).symm
    rw [hfold]
    let : IsFiniteEtale (𝟙 B) := .mk
    let E : ι → FiniteEtale B := fun _ => FiniteEtale.mk (𝟙 B)
    let F : FiniteEtale B ⥤ Scheme := FiniteEtale.forget B ⋙ CategoryTheory.Over.forget B
    let Z : FiniteEtale B := ∐ E
    let p : F.obj Z ⟶ B := Z.hom
    let e : (∐ Y) ⟶ F.obj Z := sigmaComparison F E
    let : IsIso e := inferInstanceAs (IsIso (sigmaComparison F E))
    have he : fold = e ≫ p := by
      apply Sigma.hom_ext
      intro i
      have hι : Sigma.ι Y i ≫ e = F.map (Sigma.ι E i) := ι_comp_sigmaComparison F E i
      have hp : F.map (Sigma.ι E i) ≫ p = 𝟙 B := MorphismProperty.Over.w (Sigma.ι E i)
      exact (Sigma.ι_comp_desc (fun _ : ι => 𝟙 B) i).trans
        (((Category.assoc _ _ _).symm.trans
          ((congrArg (fun a : B ⟶ F.obj Z => a ≫ p) hι).trans hp)).symm)
    rw [he]
    let : IsFinite p := (inferInstance : IsFiniteEtale Z.hom).toIsFinite
    let : Etale p := (inferInstance : IsFiniteEtale Z.hom).toEtale
    exact .mk

/-- The ideal sheaf of the union of the disjoint sections is a finite
étale boundary, with support exactly the union of the section ranges. -/
theorem exists_splitBoundaryIdealSheaf
    {X B : Scheme.{0}} (f : X ⟶ B) [IsSeparated f]
    {ι : Type} [Finite ι] (s : ι → (B ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 B)
    (hinj : ∀ z : B, Function.Injective (fun i => s i z)) :
    ∃ I : X.IdealSheafData,
      IsFiniteEtale (I.subschemeι ≫ f) ∧ (I.support : Set X) = ⋃ i, Set.range (s i) := by
  obtain ⟨hclosed, hfinite⟩ := splitBoundary_isClosedImmersion_isFiniteEtale f s hs hinj
  let Y : ι → Scheme := fun _ => B
  let d := Sigma.desc s
  let _ : IsClosedImmersion d := hclosed
  let _ : IsFiniteEtale (d ≫ f) := hfinite
  refine ⟨d.ker, ?_, ?_⟩
  · have h : inv d.toImage ≫ (d ≫ f) = d.imageι ≫ f := by
      calc
        _ = inv d.toImage ≫ (d.toImage ≫ d.imageι) ≫ f := by rw [d.toImage_imageι]
        _ = _ := by rw [Category.assoc d.toImage, IsIso.inv_hom_id_assoc]
    change IsFiniteEtale (d.imageι ≫ f)
    rw [← h]
    let _ : IsFinite (d ≫ f) := hfinite.toIsFinite
    let _ : Etale (d ≫ f) := hfinite.toEtale
    exact .mk
  · rw [Scheme.Hom.support_ker, d.isClosedEmbedding.isClosed_range.closure_eq]
    have hval (i : ι) (z : B) : d (Sigma.ι Y i z) = s i z :=
      congrArg (fun m : B ⟶ X => m z) (Sigma.ι_comp_desc s i)
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨⟨i, a⟩, rfl⟩ := (sigmaMk Y).surjective w
      rw [sigmaMk_mk]
      exact Set.mem_iUnion.mpr ⟨i, a, (hval i a).symm⟩
    · intro hz
      obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨Sigma.ι Y i a, hval i a⟩

end AnabelianGeometry.WeightFiltration
