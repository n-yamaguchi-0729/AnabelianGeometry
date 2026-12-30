/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedAbelianSpecialization

/-! # The canonical closed geometric curve chart for primary specialization -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- The closed proper fibre and its actual open complement provide the
canonical geometric curve model and commuting square used by the abelian
specialization and the characteristic-primary inertia criterion. -/
theorem completedClosedCurveChart_geometry
    {R : Type} [CommRing R] [IsLocalRing R]
    {C : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c] (O : C.Opens) :
    let k := ResidueField R
    let s := Spec.map (CommRingCat.ofHom (residue R))
    let Z := pullback c s
    let d := pullback.snd c s
    let X := pullback s (O.ι ≫ c)
    let b := pullback.snd s (O.ι ≫ c)
    let j := coefficientModelMap s c O.ι ≫ (pullbackSymmetry s c).hom
    ∀ [Nonempty (X : Scheme)],
    ∃ (_ : IsIntegral Z) (_ : SmoothOfRelativeDimension 1 d) (_ : IsProper d)
      (_ : IsIntegral X) (_ : IsNormalIntegral X) (_ : IsLocallyNoetherian X)
      (_ : CompactSpace (X : Scheme)),
      letI : Algebra k Z.functionField := (baseToFunctionField d).toAlgebra
      let M := CurveModel.ofSmoothProperCurve d
      let e : M.C ≅ Z := Iso.refl _
      let l : X ⟶ M.C := j
      IsNormalIntegral M.C ∧ IsOpenImmersion l ∧ QuasiCompact l ∧ QuasiSeparated l ∧
      b ≫ O.ι = (l ≫ e.hom) ≫ pullback.fst c s := by
  intro k s Z d X b j hNonempty
  let : Nonempty (X : Scheme) := hNonempty
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
  have hZ : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton d
  have hProper : IsProper d := inferInstanceAs (IsProper (pullback.snd c s))
  let hDim : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c s) inferInstance
  let : Smooth d := hDim.smooth
  let : IsOpenImmersion (coefficientModelMap s c O.ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback s c O.ι).flip inferInstance
  have hOpen : IsOpenImmersion j := by dsimp only [j]; infer_instance
  have hX : IsIntegral X := isIntegral_of_isOpenImmersion j
  have hNormal : IsNormalIntegral Z := Smooth.isNormalIntegral_of_isIntegral d
  have hNX : IsNormalIntegral X := IsNormalIntegral.of_isOpenImmersion j
  have hLoc : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (j ≫ d)
  let : IsNoetherian Z := LocallyOfFiniteType.isNoetherian d
  let : TopologicalSpace.NoetherianSpace (X : Scheme) :=
    j.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have hCompact : CompactSpace (X : Scheme) := TopologicalSpace.NoetherianSpace.compactSpace _
  have hqs {Y W : Scheme} (f : Y ⟶ W) [IsOpenImmersion f] : QuasiSeparated f := by
    have : Mono f := IsOpenImmersion.mono f
    have : IsSeparated f := IsSeparated.isSeparated_of_mono f
    exact IsSeparated.instQuasiSeparated f
  have hqc : QuasiCompact j := inferInstance
  refine ⟨hZ, hDim, hProper, hX, hNX, hLoc, hCompact, hNormal, hOpen, hqc, hqs j, ?_⟩
  change b ≫ O.ι = (j ≫ 𝟙 Z) ≫ pullback.fst c s
  rw [Category.comp_id]
  change b ≫ O.ι = (coefficientModelMap s c O.ι ≫ (pullbackSymmetry s c).hom) ≫
    pullback.fst c s
  rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
  exact (pullback.lift_snd _ _ _).symm

end AnabelianGeometry.WeightFiltration
