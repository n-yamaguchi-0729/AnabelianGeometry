/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryDescendedOpen
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalTrace
public import Nyll.SchemeTheory.Divisors.LocalComplement
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalResidueCurveGeometry

/-! # The completed marked model and its generic fibres -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

/-- Complete scalar extension preserves the relative split marked model and
gives the integral, normal and noetherian schemes used by specialization. -/
theorem completedSplitMarkedModel_geometry
    {A E : Type} [CommRing A] [Field E] (R : ValuationSubring E)
    [IsDiscreteValuationRing R] (i : A →+* R)
    {C : Scheme} (c : C ⟶ Spec (.of A))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    {T : Type} (m : T → (Spec (.of A) ⟶ C)) (hm : ∀ a, m a ≫ c = 𝟙 _)
    (hI : (I.support : Set C) = ⋃ a, Set.range (m a))
    (hDisj : ∀ a b, a ≠ b → Disjoint (Set.range (m a)) (Set.range (m b))) :
    let b := Spec.map (CommRingCat.ofHom i)
    let D := pullback c b
    let d := pullback.snd c b
    let B := I.comap (pullback.fst c b)
    let Q := B.supportComplement
    let n (a : T) : SchemeHomOver (𝟙 (Spec (.of R))) d :=
      ⟨baseChangeBoundarySection c b (m a) (hm a),
        baseChangeBoundarySection_snd c b (m a) (hm a)⟩
    ∃ (_ : IsIntegral D), IsProper d ∧ SmoothOfRelativeDimension 1 d ∧ GeometricallyIntegral d ∧
      IsNormalIntegral D ∧ IsLocallyNoetherian D ∧ Nonempty Q ∧
      IsFiniteEtale (B.subschemeι ≫ d) ∧
      (∀ a b, a ≠ b → Disjoint (Set.range (n a).val) (Set.range (n b).val)) ∧
      (Set.range Q.ι)ᶜ = ⋃ a, Set.range (n a).val := by
  intro b D d B Q n
  let _ : IsProper d := inferInstanceAs (IsProper (pullback.snd c b))
  let hd : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c b) inferInstance
  let _ : Smooth d := hd.smooth
  let _ : GeometricallyConnected d := inferInstanceAs (GeometricallyConnected (pullback.snd c b))
  let _ : GeometricallyIntegral d := Smooth.geometricallyIntegral_of_geometricallyConnected d
  let _ : IsIntegral D := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian d
  let _ : IsNormalIntegral D := IsNormalIntegral.of_stalks D fun z => by
    let _ : IsRegularLocalRing (D.presheaf.stalk z) :=
      Smooth.isRegularLocalRing_stalk_of_isDiscreteValuationRing R d z
    exact SchemeTheory.isIntegrallyClosed_of_isRegularLocalRing _
  let _ : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
  obtain ⟨hFin, hSupport⟩ := splitBoundary_comap c b I m hm hI
  let _ : IsFiniteEtale (B.subschemeι ≫ d) := hFin
  let n' (a : T) := (n a).val
  have hn' (a : T) : n' a ≫ d = 𝟙 _ := (n a).property
  let g := Spec.algebraMap R E
  let _ : Nonempty (pullback g (Q.ι ≫ d) : Scheme) :=
    nonempty_relativeOpenFibre_of_splitBoundary d B n' hn' hSupport Q rfl g
  have hQ : Nonempty Q := ⟨pullback.snd g (Q.ι ≫ d) (Classical.choice inferInstance)⟩
  obtain ⟨_, _, _, _, hDisjR⟩ := splitBoundary_relativeMarkedOpen c b I m hm hI hDisj
  refine ⟨inferInstance, inferInstance, hd, inferInstance, inferInstance, inferInstance,
    hQ, hFin, hDisjR, ?_⟩
  rw [Scheme.Opens.range_ι]
  change ((B.support : Set D)ᶜ)ᶜ = _
  rw [compl_compl]
  exact hSupport

end AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.WeightFiltration

/-- The generic marked model, its geometric open and the original
relative generic compactification have the structures used by inertia. -/
theorem descendedSplitMarkedGenericFibre_geometry
    {R E L : Type} [CommRing R] [Field E] [Field L] [IsAlgClosed L]
    [Algebra R E] [Algebra E L] [Algebra R L]
    {C : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    {T : Type} (m : T → (Spec (.of R) ⟶ C)) (hm : ∀ a, m a ≫ c = 𝟙 _)
    (hI : (I.support : Set C) = ⋃ a, Set.range (m a))
    (hDisj : ∀ a b, a ≠ b → Disjoint (Set.range (m a)) (Set.range (m b))) :
    let Q := I.supportComplement
    let q := Q.ι ≫ c
    let bRE := Spec.algebraMap R E
    let bEL := Spec.algebraMap E L
    let bRL := Spec.algebraMap R L
    let Cₑ := pullback c bRE
    let d := pullback.snd c bRE
    let U := pullback q bRE
    let j := (pullbackSymmetry q bRE).hom ≫ coefficientModelMap bRE c Q.ι ≫
      (pullbackSymmetry bRE c).hom
    let W := pullback bEL (j ≫ d)
    let Z := pullback c bRL
    ∃ (_ : IsIntegral Z), IsProper d ∧ SmoothOfRelativeDimension 1 d ∧
      GeometricallyIntegral d ∧ IsIntegral Cₑ ∧
      IsOpenImmersion j ∧ IsIntegral U ∧ CompactSpace U ∧ QuasiSeparatedSpace U ∧
      IsIntegral W ∧ CompactSpace W ∧ IsNormalIntegral Z := by
  intro Q q bRE bEL bRL Cₑ d U j W Z
  let _ : IsProper d := inferInstanceAs (IsProper (pullback.snd c bRE))
  let hd : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c bRE) inferInstance
  let _ : Smooth d := hd.smooth
  let _ : GeometricallyConnected d := inferInstanceAs (GeometricallyConnected (pullback.snd c bRE))
  let _ : GeometricallyIntegral d := Smooth.geometricallyIntegral_of_geometricallyConnected d
  let _ : IsIntegral Cₑ := GeometricallyIntegral.isIntegral_of_subsingleton d
  obtain ⟨hj, _, _, _, _⟩ := splitBoundary_relativeMarkedOpen c bRE I m hm hI hDisj
  let _ : IsOpenImmersion j := hj
  let _ : Nonempty (pullback bRE q : Scheme) :=
    nonempty_relativeOpenFibre_of_splitBoundary c I m hm hI Q rfl bRE
  let _ : Nonempty U := ⟨(pullbackSymmetry q bRE).inv (Classical.choice inferInstance)⟩
  let _ : IsIntegral U := isIntegral_of_isOpenImmersion j
  let _ : IsNoetherian Cₑ := LocallyOfFiniteType.isNoetherian d
  let _ : TopologicalSpace.NoetherianSpace U :=
    j.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated (j ≫ d)
  let _ : IsIntegral W := originalGeometricOpen_isIntegral E L d j
  let jW := coefficientModelMap bEL d j
  let _ : IsOpenImmersion jW := originalGeometricOpen_isOpenImmersion E L d j
  let dW := pullback.fst bEL d
  let _ : IsProper dW := originalGeometricProper_isProper E L d
  let _ : IsNoetherian (pullback bEL d) := LocallyOfFiniteType.isNoetherian dW
  let _ : TopologicalSpace.NoetherianSpace W :=
    jW.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let dZ := pullback.snd c bRL
  let hs : SmoothOfRelativeDimension 1 dZ :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c bRL) inferInstance
  let _ : Smooth dZ := hs.smooth
  let _ : GeometricallyConnected dZ := inferInstanceAs (GeometricallyConnected (pullback.snd c bRL))
  let _ : GeometricallyIntegral dZ := Smooth.geometricallyIntegral_of_geometricallyConnected dZ
  let _ : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton dZ
  let _ : IsNormalIntegral Z := Smooth.isNormalIntegral_of_isIntegral dZ
  exact ⟨inferInstance, inferInstance, hd, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end AnabelianGeometry.WeightFiltration
