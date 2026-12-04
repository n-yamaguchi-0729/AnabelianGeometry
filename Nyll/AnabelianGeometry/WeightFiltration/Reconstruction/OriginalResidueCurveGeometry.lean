/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedProperFibre
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedNativeTameKernel

/-! # The actual residue curve and its marked geometric open -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

/-- Use the coefficient-first pullback for the residue model and its marked open. -/
theorem originalMarkedProperFibre_geometry
    {B C : Scheme} (c : C ⟶ B) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c] (I : C.IdealSheafData)
    [IsFiniteEtale (I.subschemeι ≫ c)] {ι : Type} (m : ι → (B ⟶ C))
    (hm : ∀ i, m i ≫ c = 𝟙 B) (hI : (I.support : Set C) = ⋃ i, Set.range (m i))
    {k : Type} [Field k] (s : Spec (.of k) ⟶ B) :
    let Cₛ := pullback s c
    let cₛ := pullback.fst s c
    let Xₛ := pullback s (I.supportComplement.ι ≫ c)
    let iₛ := coefficientModelMap s c I.supportComplement.ι
    IsProper cₛ ∧ SmoothOfRelativeDimension 1 cₛ ∧ GeometricallyIntegral cₛ ∧
      IsIntegral Cₛ ∧ IsOpenImmersion iₛ ∧ IsIntegral Xₛ ∧
      CompactSpace Xₛ ∧ QuasiSeparatedSpace Xₛ := by
  intro Cₛ cₛ Xₛ iₛ
  have hs := (IsPullback.of_hasPullback s c).flip
  let _ : IsProper cₛ := MorphismProperty.of_isPullback (P := @IsProper) hs inferInstance
  let hd : SmoothOfRelativeDimension 1 cₛ :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hs inferInstance
  let _ : Smooth cₛ := hd.smooth
  let _ : GeometricallyConnected cₛ :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hs inferInstance
  let _ : GeometricallyIntegral cₛ := Smooth.geometricallyIntegral_of_geometricallyConnected cₛ
  let _ : IsIntegral Cₛ := GeometricallyIntegral.isIntegral_of_subsingleton cₛ
  let _ : Nonempty Xₛ := nonempty_relativeOpenFibre_of_splitBoundary
    c I m hm hI I.supportComplement rfl s
  let _ : IsOpenImmersion iₛ := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback s c I.supportComplement.ι).flip inferInstance
  let _ : IsIntegral Xₛ := isIntegral_of_isOpenImmersion iₛ
  let _ : IsNoetherian Cₛ := LocallyOfFiniteType.isNoetherian cₛ
  let _ : TopologicalSpace.NoetherianSpace Xₛ :=
    iₛ.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : QuasiSeparatedSpace Xₛ := quasiSeparatedSpace_of_quasiSeparated (iₛ ≫ cₛ)
  exact ⟨inferInstance, hd, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

/-- Through an identified open fibre, use the original residue compactification
after the literal extension of the residue field. -/
theorem originalResidueCompactification_geometry
    {k κ : Type} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    {C X V : Scheme} [IsIntegral C] [IsIntegral X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (i : X ⟶ C) [IsOpenImmersion i]
    (J : V ≅ pullback (Spec.algebraMap k κ) (i ≫ c)) :
    let t := Spec.algebraMap k κ
    let Z := pullback c t
    let d := pullback.snd c t
    let j := J.hom ≫ coefficientModelMap t c i ≫ (pullbackSymmetry t c).hom
    ∃ (_ : IsIntegral Z) (_ : IsProper d) (_ : SmoothOfRelativeDimension 1 d)
      (_ : IsNormalIntegral Z) (_ : IsIntegral V) (_ : IsNormalIntegral V)
      (_ : IsLocallyNoetherian V),
      IsOpenImmersion j ∧ QuasiCompact j ∧ QuasiSeparated j := by
  intro t Z d j
  let _ : IsIntegral Z := isIntegral_pullback_Spec_field k c t
  let _ : IsProper d := inferInstanceAs (IsProper (pullback.snd c t))
  let hd : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c t) inferInstance
  let _ : Smooth d := hd.smooth
  let _ : IsNormalIntegral Z := Smooth.isNormalIntegral_of_isIntegral d
  let _ : IsIntegral (pullback t (i ≫ c)) := originalGeometricOpen_isIntegral k κ c i
  let _ : IsIntegral V := IsIntegral.of_isIso J.inv
  let _ : IsOpenImmersion (coefficientModelMap t c i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback t c i).flip inferInstance
  let _ : IsOpenImmersion j := by dsimp only [j]; infer_instance
  let _ : Smooth (j ≫ d) := inferInstance
  let _ : IsNormalIntegral V := Smooth.isNormalIntegral_of_isIntegral (j ≫ d)
  let _ : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (j ≫ d)
  let _ : IsNoetherian Z := LocallyOfFiniteType.isNoetherian d
  let _ : TopologicalSpace.NoetherianSpace V :=
    j.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  exact ⟨inferInstance, inferInstance, hd, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance⟩

end AnabelianGeometry.WeightFiltration
