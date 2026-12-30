/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.ReducedLocalBase
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedMarkedFibreGeometry

/-! # Geometry and Picard data of the completed marked model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups IsLocalRing NeronModelInfra
open ValuationTheory.DiscreteValuationField GoodReductionJacobian

namespace AnabelianGeometry.WeightFiltration

/-- The exact label of the integral marking gives the relative Picard
scheme of the same completed model. -/
theorem exists_completedMarkedModel_relativePicard_at_section
    {A E : Type} [CommRing A] [Field E] (R : ValuationSubring E)
    [IsDiscreteValuationRing R] (i : A →+* R)
    {C : Scheme} (c : C ⟶ Spec (.of A))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (mark : Spec (.of A) ⟶ C) (hm : mark ≫ c = 𝟙 _) :
    let b := Spec.map (CommRingCat.ofHom i)
    let d := Limits.pullback.snd c b
    let ε : SchemeHomOver (𝟙 (Spec (.of R))) d :=
      ⟨baseChangeBoundarySection c b mark hm, baseChangeBoundarySection_snd c b mark hm⟩
    ∃ J : RelativePic0Designation R d,
      Nonempty (RepresentsRelSubPic d ε (algEquivZeroCut d ε) J) ∧
        Smooth J.toBase ∧ IsProper J.toBase ∧ GeometricallyConnected J.toBase := by
  intro b d ε
  let _ : IsProper d := inferInstanceAs (IsProper (Limits.pullback.snd c b))
  let hd : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c b) inferInstance
  let _ : Smooth d := hd.smooth
  let _ : GeometricallyConnected d :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.snd c b))
  let _ : GeometricallyIntegral d := Smooth.geometricallyIntegral_of_geometricallyConnected d
  exact exists_representsRelSubPic_of_reducedLocalRing R d ε

/-- The literal original residue curve and the marked completed closed open
have the curve and open-immersion properties used by the native specialization. -/
theorem originalCompletedMarkedCurve_residue_geometry
    {A R k : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Field k]
    [Algebra k (ResidueField R)] [IsAlgClosed (ResidueField R)]
    (b₀ : A →+* R) (e : ResidueField A ≃+* k)
    {C : Scheme} (c : C ⟶ Spec (.of A)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c] (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    {T : Type} (m : T → (Spec (.of A) ⟶ C)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hI : (I.support : Set C) = ⋃ i, Set.range (m i)) :
    let b := Spec.map (CommRingCat.ofHom b₀)
    let s := Spec.map (CommRingCat.ofHom (e.toRingHom.comp (residue A)))
    let β := Spec.algebraMap k (ResidueField R)
    let r := Spec.map (CommRingCat.ofHom (residue R))
    let d : Limits.pullback c b ⟶ Spec (.of R) := Limits.pullback.snd c b
    let Q := (I.comap (Limits.pullback.fst c b)).supportComplement
    let Cₛ := Limits.pullback s c
    let cₛ := Limits.pullback.fst s c
    let Xₛ := Limits.pullback s (I.supportComplement.ι ≫ c)
    let iₛ := coefficientModelMap s c I.supportComplement.ι
    let Vₛ := Limits.pullback r (Q.ι ≫ d)
    let Wₛ := Limits.pullback β (iₛ ≫ cₛ)
    let Z := Limits.pullback cₛ β
    let dZ := Limits.pullback.snd cₛ β
    ∀ Jₛ : Vₛ ≅ Wₛ,
      let jₛ := Jₛ.hom ≫ coefficientModelMap β cₛ iₛ ≫ (pullbackSymmetry β cₛ).hom
      IsProper cₛ ∧ SmoothOfRelativeDimension 1 cₛ ∧ GeometricallyIntegral cₛ ∧
      IsIntegral Cₛ ∧ IsOpenImmersion iₛ ∧ IsIntegral Xₛ ∧
      CompactSpace Xₛ ∧ QuasiSeparatedSpace Xₛ ∧
      ∃ (_ : IsIntegral Z) (_ : IsIntegral Vₛ),
        IsProper dZ ∧ SmoothOfRelativeDimension 1 dZ ∧
        IsNormalIntegral Z ∧ IsNormalIntegral Vₛ ∧ IsLocallyNoetherian Vₛ ∧
        IsOpenImmersion jₛ ∧ QuasiCompact jₛ ∧ QuasiSeparated jₛ := by
  intro b s β r d Q Cₛ cₛ Xₛ iₛ Vₛ Wₛ Z dZ Jₛ jₛ
  obtain ⟨hProper, hSmooth, hGeomInt, hInt, hOpen, hXInt, hXComp, hXSep⟩ :=
    originalMarkedProperFibre_geometry c I m hm hI s
  let _ : IsProper cₛ := hProper
  let _ : SmoothOfRelativeDimension 1 cₛ := hSmooth
  let _ : GeometricallyIntegral cₛ := hGeomInt
  let _ : IsIntegral Cₛ := hInt
  let _ : IsIntegral Xₛ := hXInt
  let _ : IsOpenImmersion iₛ := hOpen
  obtain ⟨hZInt, hZProp, hZDim, hZNorm, hVInt, hVNorm, hVNoeth, hJOpen, hJComp, hJSep⟩ :=
    originalResidueCompactification_geometry cₛ iₛ Jₛ
  exact ⟨hProper, hSmooth, hGeomInt, hInt, hOpen, hXInt, hXComp, hXSep, hZInt, hVInt, hZProp, hZDim,
    hZNorm, hVNorm, hVNoeth, hJOpen, hJComp, hJSep⟩

end AnabelianGeometry.WeightFiltration
