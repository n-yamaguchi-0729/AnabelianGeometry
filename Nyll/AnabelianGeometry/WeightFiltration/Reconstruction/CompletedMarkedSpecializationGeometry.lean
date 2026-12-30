/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedMarkedNativeGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedCurveGeometry

/-! # Geometry of a completed marked specialization -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open EtaleFundamentalGroups NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

/-- The marked completion, residue and generic fibres provide their geometric
structures over the same chosen coefficient map. The relative Picard
designation is available at every mark, including the vacuous case. -/
theorem completedMarkedSpecialization_geometry
    {A E L k : Type} [CommRing A] [IsLocalRing A] [Field E] [Field L] [Field k]
    [IsAlgClosed L] (R : ValuationSubring E) [IsDiscreteValuationRing R]
    [Algebra E L] [Algebra R L] [Algebra k (ResidueField R)] [IsAlgClosed (ResidueField R)]
    (i : A →+* R) (e : ResidueField A ≃+* k)
    {C : Scheme} (c : C ⟶ Spec (.of A)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c] (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    {T : Type} (m : T → (Spec (.of A) ⟶ C)) (hm : ∀ t, m t ≫ c = 𝟙 _)
    (hI : (I.support : Set C) = ⋃ t, Set.range (m t))
    (hInj : ∀ z : Spec (.of A), Function.Injective (fun t => m t z)) :
    let b := Spec.map (CommRingCat.ofHom i)
    let s := Spec.map (CommRingCat.ofHom (e.toRingHom.comp (residue A)))
    let r := Spec.map (CommRingCat.ofHom (residue R))
    let β := Spec.algebraMap k (ResidueField R)
    let d := pullback.snd c b
    let B := I.comap (pullback.fst c b)
    let Q := B.supportComplement
    let O := Q.ι ≫ d
    let cs := pullback.fst s c
    let js := coefficientModelMap s c I.supportComplement.ι
    let mR (t : T) : SchemeHomOver (𝟙 (Spec (.of R))) d :=
      ⟨baseChangeBoundarySection c b (m t) (hm t),
        baseChangeBoundarySection_snd c b (m t) (hm t)⟩
    ∀ (Jₛ : pullback r O ≅ pullback β (js ≫ cs)),
    (type_of% (completedSplitMarkedModel_geometry R i c I m hm hI
      (originalMarkedSections_disjoint_ranges c m hm hInj))) ∧
    (type_of% (originalCompletedMarkedCurve_residue_geometry i e c I m hm hI Jₛ)) ∧
    (∀ j₀ : T,
      type_of% (exists_completedMarkedModel_relativePicard_at_section R i c (m j₀) (hm j₀))) ∧
    ∃ (_ : IsProper d) (_ : SmoothOfRelativeDimension 1 d) (_ : GeometricallyConnected d)
      (_ : IsFiniteEtale (B.subschemeι ≫ d)),
      ∃ (hSupport : (B.support : Set (pullback c b : Scheme)) = ⋃ t, Set.range (mR t).val)
        (hDisjoint : ∀ t u, t ≠ u → Disjoint (Set.range (mR t).val) (Set.range (mR u).val)),
      (type_of% (descendedSplitMarkedGenericFibre_geometry (E := E) (L := L) d B
        (fun t => (mR t).val) (fun t => (mR t).property) hSupport hDisjoint)) := by
  intro b s r β d B Q O cs js mR Jₛ
  have hRel := completedSplitMarkedModel_geometry R i c I m hm hI
    (originalMarkedSections_disjoint_ranges c m hm hInj)
  have hRes := originalCompletedMarkedCurve_residue_geometry i e c I m hm hI Jₛ
  have hPic (j₀ : T) := exists_completedMarkedModel_relativePicard_at_section R i c (m j₀) (hm j₀)
  refine ⟨hRel, hRes, hPic, ?_⟩
  obtain ⟨_, hProp, hSmooth, _, _, _, _, hEt, hDisjoint, _⟩ := hRel
  let : IsProper d := hProp
  let : SmoothOfRelativeDimension 1 d := hSmooth
  let : GeometricallyConnected d := inferInstanceAs (GeometricallyConnected (pullback.snd c b))
  let : IsFiniteEtale (B.subschemeι ≫ d) := hEt
  have hSupport : (B.support : Set (pullback c b : Scheme)) = ⋃ t, Set.range (mR t).val :=
    (splitBoundary_comap c b I m hm hI).2
  refine ⟨hProp, hSmooth, inferInstance, hEt, hSupport, hDisjoint, ?_⟩
  exact descendedSplitMarkedGenericFibre_geometry (E := E) (L := L) d B
    (fun t => (mR t).val) (fun t => (mR t).property) hSupport hDisjoint

end AnabelianGeometry.WeightFiltration
