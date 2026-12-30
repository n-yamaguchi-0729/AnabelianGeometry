module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteStageTopBoundarySquare
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FiniteStageTopBoundaryModel
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart

/-! # A finite-stage top cover with its original arithmetic and geometric boundaries -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Tame

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  (E : IntermediateField k κ) [PerfectField E]
  {C X : Scheme} [IsIntegral X] (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : X ⟶ C) [IsOpenImmersion j]

local notation "bE" => Spec.algebraMap k E
local notation "bκ" => Spec.algebraMap k κ
local notation "ψ" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (IntermediateField.val E)))
local notation "Xg" => (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "Cg" => (pullback (Spec.algebraMap k κ) c : Scheme)
local notation "cg" => pullback.fst bκ c
local notation "jg" => coefficientModelMap bκ c j
local notation "M" => originalGeometricOpenPairModel k κ c j
local notation "S" => CurveModel.openBoundaryPlaces M jg

variable [IsNormalIntegral (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsLocallyNoetherian (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  (W : FiniteEtale (pullback (Spec.algebraMap k E) (j ≫ c))) [IsConnected W]

local notation "w" => W.hom ≫ pullback.fst bE (j ≫ c)
local notation "Yg" => (pullback ψ (W.hom ≫ pullback.fst bE (j ≫ c)) : Scheme)
local notation "p" => finiteStageGeometricCoverMap k κ E (j ≫ c) W
local notation "Y" => FiniteEtale.mk p

/-- The finite-stage model and the literal proper geometric model have
matching open immersions over the same coefficients. The top boundary
places are the literal restriction preimage in the original field cover. -/
theorem exists_finiteStageLiteralBoundaryData (hY : IsGalois Y) (hS : (S).Nonempty) :
    let : IsGalois Y := hY
    let : IsIntegral (Y).left := isIntegral_left_of_isConnected_finiteEtale Y
    let F := Scheme.functionField Xg
    let L := (Y).left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra Y
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected Y
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale Y hY
    let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    let : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
    ∃ (N : Scheme) (n : N ⟶ Spec (.of E)) (i : W.left ⟶ N),
      IsProper n ∧ SmoothOfRelativeDimension 1 n ∧ GeometricallyIntegral n ∧
      IsOpenImmersion i ∧ i ≫ n = w ∧
      ∃ (P : CurveModel κ L) (e : P.C ≅ pullback n ψ) (iP : (Y).left ⟶ P.C),
        IsCurveOver κ L ∧ Algebra.EssFiniteType κ L ∧ IsOpenImmersion iP ∧
        e.hom ≫ pullback.snd n ψ = P.toBase ∧
        iP ≫ e.hom ≫ pullback.fst n ψ = pullback.snd ψ w ≫ i ∧
        iP ≫ P.toBase = pullback.fst ψ w ∧
        ∃ hDense : DenseRange iP,
          (∀ z : L, iP.denseFieldMap hDense (P.ffEquiv z) = z) ∧
          P.openBoundaryPlaces iP = {v : Place κ L | v.restrict F ∈ S} ∧
          Finite (Place.galoisPlacePreimage (L := L) S) ∧ Nonempty (P.openBoundaryPlaces iP) := by
  intro galY intY F L algFL dimFL galFL algKL tw
  let : ConnectedSpace (pullback (Spec.algebraMap E κ)
      (W.hom ≫ pullback.fst (Spec.algebraMap k E) (j ≫ c)) : Scheme) :=
    inferInstanceAs (ConnectedSpace (Y).left)
  obtain ⟨N, n, i, d, hProper, hSmooth, hGeom, hi, hd, hn, hiBase, hiSquare, hb⟩ :=
    exists_finiteStageCover_compactification (κ := κ) c j W
  let : IsOpenImmersion i := hi
  let : IsFinite d := hd
  obtain ⟨ig, dg, hiG, hdG, hiFst, hiSnd, hdFst, hs, hbd⟩ :=
    exists_finiteStageTopBoundarySquare E c j W n i d hn hiBase hiSquare hb
  let : IsOpenImmersion ig := hiG
  let : IsFinite dg := hdG
  let : IsProper n := hProper
  let : SmoothOfRelativeDimension 1 n := hSmooth
  let : GeometricallyIntegral n := hGeom
  let ng := pullback.fst ψ n
  let bq := (IsPullback.of_hasPullback ψ n).flip
  let : IsIntegral (pullback ψ n : Scheme) :=
    GeometricallyIntegral.geometrically_isIntegral (f := n) ψ (pullback.snd ψ n) ng bq
  let : IsProper ng := MorphismProperty.of_isPullback (P := @IsProper) bq inferInstance
  let : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  let : SmoothOfRelativeDimension 1 ng :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) bq inferInstance
  obtain ⟨P, e, iP, hCurve, hft, he, hei, hiP, hDense, hfield, hBoundary, hFin, hNe⟩ :=
    @exists_literalTopBoundaryModel κ inferInstance inferInstance Cg Xg (pullback ψ n)
      inferInstance inferInstance inferInstance inferInstance inferInstance
      cg inferInstance inferInstance jg inferInstance Y hY ng inferInstance inferInstance
      ig hiG dg hdG hdFst hs hbd hS
  let eP := e ≪≫ pullbackSymmetry ψ n
  let sym := pullbackSymmetry ψ n
  have heP : eP.hom ≫ pullback.snd n ψ = P.toBase :=
    (Category.assoc e.hom sym.hom (pullback.snd n ψ)).trans
      ((congrArg (e.hom ≫ ·) (pullbackSymmetry_hom_comp_snd ψ n)).trans he)
  have hpr : eP.hom ≫ pullback.fst n ψ = e.hom ≫ pullback.snd ψ n :=
    (Category.assoc e.hom sym.hom (pullback.fst n ψ)).trans
      (congrArg (e.hom ≫ ·) (pullbackSymmetry_hom_comp_fst ψ n))
  have hproj : iP ≫ eP.hom ≫ pullback.fst n ψ = pullback.snd ψ w ≫ i :=
    (congrArg (iP ≫ ·) hpr).trans
      ((Category.assoc iP e.hom (pullback.snd ψ n)).symm.trans
        ((congrArg (· ≫ pullback.snd ψ n) hei).trans hiSnd))
  have hbase : iP ≫ P.toBase = pullback.fst ψ w :=
    (congrArg (iP ≫ ·) he.symm).trans
      ((Category.assoc iP e.hom ng).symm.trans ((congrArg (· ≫ ng) hei).trans hiFst))
  exact ⟨N, n, i, hProper, hSmooth, hGeom, hi, hiBase,
    P, eP, iP, hCurve, hft, hiP, heP, hproj, hbase, hDense, hfield, hBoundary, hFin, hNe⟩

end EtaleFundamentalGroups.Tame
