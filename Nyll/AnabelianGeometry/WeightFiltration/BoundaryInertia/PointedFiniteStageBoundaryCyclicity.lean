module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedFiniteStageCover
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.TameMixedInertiaFiniteStageCyclicity
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteStageGenericFieldSetup

/-! # Cyclic inertia on the specified pointed geometric cover -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open SchemeTheory AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Tame

private theorem surjective_algebraMap_pullback_snd
    {K L : Type} [Field K] [Field L] [Algebra K L]
    {X : Scheme} (f : X ⟶ Spec (.of K)) :
    Function.Surjective (pullback.snd (Spec.algebraMap K L) f) := by
  have h : Function.Surjective (Spec.algebraMap K L) :=
    fun z => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ z⟩
  rw [← Set.range_eq_univ, Scheme.Pullback.range_snd, Set.range_eq_univ.mpr h, Set.preimage_univ]

section

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.algebraMap k E)]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : X ⟶ C) [IsOpenImmersion j]

local notation "bE" => Spec.algebraMap k E
local notation "bκ" => Spec.algebraMap k κ
local notation "ψ" => Spec.algebraMap E κ
local notation "f" => j ≫ c
local notation "Xg" => (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "Cg" => (pullback (Spec.algebraMap k κ) c : Scheme)
local notation "cg" => pullback.fst bκ c
local notation "jg" => coefficientModelMap bκ c j
local notation "pX" => pullback.snd bκ (j ≫ c)
local notation "pC" => pullback.snd bκ c
local notation "dE" => pullback.fst bE (j ≫ c)
local notation "aE" => pullback.snd bE (j ≫ c)
local notation "M" => originalGeometricOpenPairModel k κ c j
local notation "S" => CurveModel.openBoundaryPlaces M jg

variable [IsNormalIntegral (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsLocallyNoetherian (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
  (U : OpenSubgroup π₁ᵉᵗ(x)) (B : PointedFiniteStageCover k κ E (j ≫ c) x U)

local notation "W" => B.cover
local notation "w" => B.cover.hom ≫ dE
local notation "p" => finiteStageGeometricCoverMap k κ E (j ≫ c) (B.cover)
local notation "Y" => FiniteEtale.mk p

/-- The actual finite geometric cover at a pointed stage has cyclic
boundary stabilizers when its original open subgroup contains the tame kernel. -/
theorem pointedFiniteStageBoundary_isCyclic (hY : IsGalois Y)
    (_htame : (tameProjection c j x).toMonoidHom.ker ≤ U.toSubgroup) :
    let : IsGalois Y := hY
    let : IsIntegral (Y).left := isIntegral_left_of_isConnected_finiteEtale Y
    let F := Scheme.functionField Xg
    let L := (Y).left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra Y
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected Y
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale Y hY
    let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    let : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
    ∀ s : Place.galoisPlacePreimage (L := L) S,
      IsCyclic (MulAction.stabilizer Gal(L/F) s) := by
  intro galY intY F L algFL dimFL galFL algKL tw
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  let : IsIntegral ((𝟭 Scheme).obj (Y).left) := inferInstanceAs (IsIntegral (Y).left)
  let : IsFiniteEtale aE := MorphismProperty.pullback_snd
    (P := (show MorphismProperty Scheme from @IsFiniteEtale)) bE f inferInstance
  let : IsFiniteEtale (W).hom := (W).prop
  let Wa : FiniteEtale X := FiniteEtale.mk ((W).hom ≫ aE)
  let : ConnectedSpace Wa.left := B.connected
  let : IsConnected Wa := isConnected_of_connectedSpace_left Wa
  let t := (fiberObjEquivHom x Wa).symm (Over.homMk B.point B.overOriginal)
  let hB := pointedFundamentalGroupHom ((W).hom ≫ aE) B.point x B.overOriginal
  have hstab : MulAction.stabilizer π₁ᵉᵗ(x) t = hB.toMonoidHom.range :=
    (pointedFundamentalGroupHom_range_eq_stabilizer Wa B.point x B.overOriginal).symm
  have hT : (tameProjection c j x).toMonoidHom.ker ≤ MulAction.stabilizer π₁ᵉᵗ(x) t := by
    intro a ha
    rw [hstab]
    have hu := _htame ha
    let b := B.groupEquiv.symm ⟨a, hu⟩
    exact ⟨b, (B.groupEquiv_apply b).symm.trans
      (congrArg Subtype.val (B.groupEquiv.apply_symm_apply ⟨a, hu⟩))⟩
  have hw : w ≫ bE = Wa.hom ≫ j ≫ c := by
    rw [Category.assoc, pullback.condition]
    exact (Category.assoc (W).hom aE f).symm
  let q : (Y).left ⟶ Wa.left := pullback.snd ψ w
  let : IsIntegralHom bκ := algebraicCoefficient_specMap_isIntegral k κ
  have hp : DenseRange pX := (surjective_algebraMap_pullback_snd f).denseRange
  have hd : DenseRange pC := (surjective_algebraMap_pullback_snd c).denseRange
  have hq : DenseRange q := (surjective_algebraMap_pullback_snd w).denseRange
  have hbase : IsPullback pX (jg ≫ cg) f bκ := by
    rw [originalGeometricOpen_structure k κ c j]
    exact (IsPullback.of_hasPullback bκ f).flip
  have htop : IsPullback q ((Y).hom ≫ jg ≫ cg) w ψ := by
    rw [originalGeometricOpen_structure k κ c j]
    have hpκ : (Y).hom ≫ pullback.fst bκ f = pullback.fst ψ w :=
      finiteStageGeometricCoverMap_comp_coefficient k κ E f W
    rw [hpκ]
    exact (IsPullback.of_hasPullback ψ w).flip
  have hgeom := finiteStageGeometricStabilizer_isCyclic c cg j jg Wa Y hY
    x t hT w hw pX q pC hp hq hd hbase htop
    (originalGeometricOpen_projection k κ c j)
    (finiteStageGeometricCoverMap_comp k κ E f W)
    (fun z hz => by
      rw [range_originalGeometricOpen k κ c j] at hz
      exact hz)
  let algGeom : Algebra κ L := (baseToFunctionField ((Y).hom ≫ jg ≫ cg)).toAlgebra
  let Pred (a : Algebra κ L) (t : @IsScalarTower κ F L _ _ a.toSMul) : Prop :=
    letI : Algebra κ L := a
    letI : IsScalarTower κ F L := t
    ∀ s : Place.galoisPlacePreimage (L := L) S,
      IsCyclic (MulAction.stabilizer Gal(L/F) s)
  have halg : algGeom = algKL := by
    apply Algebra.algebra_ext
    intro a
    exact (Scheme.Hom.functionFieldMap_baseToFunctionField (jg ≫ cg)
      (Y).hom (finiteEtale_hom_denseRange_of_isConnected Y) a).symm
  let tgeom : @IsScalarTower κ F L _ _ algGeom.toSMul := by
    rw [halg]
    exact tw
  have hg : Pred algGeom tgeom := hgeom
  have hPred (a a' : Algebra κ L) (hh : a = a')
      (t : @IsScalarTower κ F L _ _ a.toSMul) (t' : @IsScalarTower κ F L _ _ a'.toSMul) :
      Pred a t = Pred a' t' := by
    subst a'
    rfl
  exact (hPred algGeom algKL halg tgeom tw).mp hg

end

end EtaleFundamentalGroups.Tame
