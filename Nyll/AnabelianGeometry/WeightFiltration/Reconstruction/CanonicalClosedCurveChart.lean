/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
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

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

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
  let : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton d
  let : IsProper d := inferInstanceAs (IsProper (pullback.snd c s))
  let hDim : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c s) inferInstance
  let : Smooth d := hDim.smooth
  let : IsOpenImmersion (coefficientModelMap s c O.ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback s c O.ι).flip inferInstance
  let : IsOpenImmersion j := by dsimp only [j]; infer_instance
  let : IsIntegral X := isIntegral_of_isOpenImmersion j
  let : IsNormalIntegral Z := Smooth.isNormalIntegral_of_isIntegral d
  let : IsNormalIntegral X := IsNormalIntegral.of_isOpenImmersion j
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (j ≫ d)
  let : IsNoetherian Z := LocallyOfFiniteType.isNoetherian d
  let : TopologicalSpace.NoetherianSpace (X : Scheme) :=
    j.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let : Algebra k Z.functionField := (baseToFunctionField d).toAlgebra
  let M := CurveModel.ofSmoothProperCurve d
  let l : X ⟶ M.C := j
  let : IsNormalIntegral M.C := inferInstanceAs (IsNormalIntegral Z)
  let : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion j)
  let : QuasiCompact l := inferInstanceAs (QuasiCompact j)
  let : QuasiSeparated l := inferInstanceAs (QuasiSeparated j)
  refine ⟨inferInstance, hDim, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  change b ≫ O.ι = (j ≫ 𝟙 Z) ≫ pullback.fst c s
  rw [Category.comp_id]
  change b ≫ O.ι = (coefficientModelMap s c O.ι ≫ (pullbackSymmetry s c).hom) ≫
    pullback.fst c s
  rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
  exact (pullback.lift_snd _ _ _).symm

end AnabelianGeometry.WeightFiltration
