/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStagePointCoordinates
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageBoundary
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceCurveModel
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality
public import Nyll.EtaleFundamentalGroups.Inertia.SourcePlaceRestriction
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveModelIsoFunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverGeometricity
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.Normalization.SourceIso
public import Nyll.EtaleFundamentalGroups.Normalization.UnramifiedGeometricInertia
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointDecomposition
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.Topology.Continuous
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Normalization
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Algebra.Tower
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationPoints
public import Mathlib.Algebra.Group.DivInvMonoid
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The actual constant-stage places under original ambient automorphisms

The restriction of an original ambient automorphism to the actual constant
stage extends to its actual smooth proper model. Its original generic-source
square proves that this model automorphism lies over the original curve.
Uniqueness in the normalization then identifies its action on every original
first-cover center. Finally the original stalk coefficient square identifies
the place action with the literal inverse-image valuation ring.

The inverse in the first-cover action is required by its left-action
convention; the field-isomorphism place restriction itself uses the given
field automorphism, without an additional inverse.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open AlgebraicCurve EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open FunctionField FunctionField.RayClass ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] genericCompositeQuasiCompact genericCompositeQuasiSeparated

private local instance integralOpenDominant
    {X U : Scheme} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

attribute [local instance] GeometricallyIrreducible.geometricallyConnected
  constantCover_isConnected finite_finiteConstantsInClosure constantField_specMap_isFiniteEtale
  constantStageConstants_isSepClosure

/-- The original smooth proper model realizes a prescribed automorphism
of its supplied generic field, with the literal generic-source square. -/
private theorem exists_sourceModelAutomorphism
    {k L : Type} [Field k] [Field L] [Algebra k L]
    {Y : Scheme} [IsIntegral Y]
    (c : Y ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (p : Spec (.of L) ⟶ Y) [IsDominant p] [IsPreimmersion p]
    (hp : p ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (τ : L ≃ₐ[k] L) :
    ∃ d : Y ≅ Y, d.hom ≫ c = c ∧
      p ≫ d.hom = Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ p := by
  let M := CurveModel.ofGenericFieldSource c p hp
  obtain ⟨d, hd, hfield⟩ :=
    CurveModel.exists_iso_comp_toBase_eq_functionFieldMap_eq τ.symm M M
  have hdense : DenseRange d.hom := d.hom.homeomorph.surjective.denseRange
  have hgeneric : Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y) = p :=
    CurveModel.ofGenericFieldSource_generic c p hp
  have hcoeff : M.ffEquiv.symm.toRingHom.comp (d.hom.denseFieldMap hdense) =
      τ.toRingHom.comp M.ffEquiv.symm.toRingHom := by
    apply RingHom.ext
    intro z
    obtain ⟨a, rfl⟩ := M.ffEquiv.surjective z
    change M.ffEquiv.symm (d.hom.denseFieldMap hdense (M.ffEquiv a)) =
      τ (M.ffEquiv.symm (M.ffEquiv a))
    have hfieldAt : d.hom.denseFieldMap hdense (M.ffEquiv a) =
        M.ffEquiv (τ a) := hfield hdense a
    exact (congrArg (fun z : Y.functionField => M.ffEquiv.symm z) hfieldAt).trans
      ((M.ffEquiv.symm_apply_apply (τ a)).trans
        (congrArg (fun b : L => τ b) (M.ffEquiv.symm_apply_apply a)).symm)
  let sourceMap : Spec (.of L) ⟶ Spec Y.functionField :=
    Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom)
  let fieldMap : Spec Y.functionField ⟶ Spec Y.functionField :=
    Spec.map (CommRingCat.ofHom (d.hom.denseFieldMap hdense))
  let autMap : Spec (.of L) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom τ.toRingHom)
  let genericMap : Spec Y.functionField ⟶ Y := Y.fromSpecStalk (genericPoint Y)
  have coefficientSquare : sourceMap ≫ fieldMap = autMap ≫ sourceMap := by
    have sourceComposition :=
      (congrArg (fun coefficient : Y.functionField ⟶ CommRingCat.of L =>
        Spec.map coefficient)
        (CommRingCat.ofHom_comp (d.hom.denseFieldMap hdense)
          M.ffEquiv.symm.toRingHom)).trans
            (Spec.map_comp (CommRingCat.ofHom (d.hom.denseFieldMap hdense))
              (CommRingCat.ofHom M.ffEquiv.symm.toRingHom))
    have targetComposition :=
      (congrArg (fun coefficient : Y.functionField ⟶ CommRingCat.of L =>
        Spec.map coefficient)
        (CommRingCat.ofHom_comp M.ffEquiv.symm.toRingHom τ.toRingHom)).trans
          (Spec.map_comp (CommRingCat.ofHom M.ffEquiv.symm.toRingHom)
            (CommRingCat.ofHom τ.toRingHom))
    have coefficientMap := congrArg
      (fun coefficient : Y.functionField →+* L => Spec.map (CommRingCat.ofHom coefficient))
      hcoeff
    exact sourceComposition.symm.trans (coefficientMap.trans targetComposition)
  have genericSquare : fieldMap ≫ genericMap = genericMap ≫ d.hom :=
    Spec_functionFieldMap_fromSpecStalk d.hom hdense
  have sourceCoordinate : sourceMap ≫ genericMap = p := hgeneric
  have sourceStart := congrArg
    (fun q : Spec (.of L) ⟶ Y => q ≫ d.hom) sourceCoordinate.symm
  have genericTransport := congrArg
    (fun q : Spec Y.functionField ⟶ Y => sourceMap ≫ q) genericSquare.symm
  have coefficientPoint := congrArg
    (fun q : Spec (.of L) ⟶ Spec Y.functionField => q ≫ genericMap) coefficientSquare
  have sourceEnd := congrArg
    (fun q : Spec (.of L) ⟶ Y => autMap ≫ q) sourceCoordinate
  refine ⟨d, hd, ?_⟩
  exact sourceStart.trans ((Category.assoc sourceMap genericMap d.hom).trans
    (genericTransport.trans ((Category.assoc sourceMap fieldMap genericMap).symm.trans
      (coefficientPoint.trans ((Category.assoc autMap sourceMap genericMap).trans sourceEnd)))))

/-- The original supplied-source place square for a field isomorphism,
allowing the two models' finite constants to have different coordinates. -/
private theorem sourcePlace_fieldIso
    {k E₁ E₂ F L : Type} [Field k] [Field E₁] [Field E₂] [Field F] [Field L]
    [Algebra k E₁] [Algebra k E₂] [Algebra k F] [Algebra k L]
    [Algebra E₁ F] [Algebra E₂ L]
    [IsScalarTower k E₁ F] [IsScalarTower k E₂ L]
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (cX : X ⟶ Spec (.of E₁)) [SmoothOfRelativeDimension 1 cX]
    (cY : Y ⟶ Spec (.of E₂)) [SmoothOfRelativeDimension 1 cY]
    (pX : Spec (.of F) ⟶ X) [IsDominant pX] [IsPreimmersion pX]
    (hpX : pX ≫ cX = Spec.map (CommRingCat.ofHom (algebraMap E₁ F)))
    (pY : Spec (.of L) ⟶ Y) [IsDominant pY] [IsPreimmersion pY]
    (hpY : pY ≫ cY = Spec.map (CommRingCat.ofHom (algebraMap E₂ L)))
    (τ : F ≃ₐ[k] L) (d : Y ≅ X)
    (hsource : pY ≫ d.hom = Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ pX)
    (y : closedPoints Y) :
    fieldIsoPlaceRestrict τ ((closedPointSourcePlace cY pY hpY y).forgetConstants (K := k)) =
      (closedPointSourcePlace cX pX hpX (finiteSourceClosedPoint d.hom y)).forgetConstants
        (K := k) := by
  let : Algebra F L := τ.toRingHom.toAlgebra
  have : IsScalarTower k F L :=
    IsScalarTower.of_algebraMap_eq (fun a => (τ.commutes a).symm)
  let e := FunctionField.fieldIsoAsAlgEquiv τ.toRingEquiv
  have : FiniteDimensional F L :=
    FiniteDimensional.of_surjective e.toLinearMap e.surjective
  change ((closedPointSourcePlace cY pY hpY y).forgetConstants (K := k)).restrict F = _
  exact closedPointSourcePlace_restrict_forgetBothConstants
    cX cY pX hpX pY hpY d.hom hsource y

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]

/-- The original open source is geometrically integral over the original constants. -/
local instance constantStagePointConjugation_openGeometricallyIntegral :
    GeometricallyIntegral (j ≫ c) := by
  have : Surjective (j ≫ c) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j c

local instance constantStagePointConjugation_openGeometricallyConnected :
    GeometricallyConnected (j ≫ c) := by
  have h := constantStagePointConjugation_openGeometricallyIntegral
    (k := k) (c := c) (j := j)
  have : GeometricallyIrreducible (j ≫ c) :=
    (GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible.le _ _ _ h).2
  exact GeometricallyIrreducible.geometricallyConnected (j ≫ c)

variable [Algebra (RatFunc k) U.functionField]
  [let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField]
  (n : ℕ) [NeZero n]

local notation "K" => U.functionField
local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K Ω n))
local notation "W" =>
  (CategoryTheory.Functor.obj (pullback (j ≫ c))) (originalConstantFieldCover k E)
local notation "Y" => constantBaseChangeCompactification k E c
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "b" =>
  Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k E))) c
local notation "p" => constantDegreeStageGenericSource k κ Ω (j ≫ c) n
local notation "hp" => constantStageGenericSource_base k κ Ω c j n
local notation "p₀" => U.fromSpecStalk (genericPoint U)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

/-- The actual finite constant stage is finite-dimensional over the original constants. -/
local instance constantStagePointConjugation_constantsFiniteDimensional : FiniteDimensional k E :=
  (finiteConstantsInClosure k κ n).finiteDimensional

/-- The actual constant-stage compactification has the base-changed smooth structure. -/
local instance constantStagePointConjugation_stageSmooth : SmoothOfRelativeDimension 1 cE :=
  inferInstanceAs (SmoothOfRelativeDimension 1
    (Limits.pullback.fst (originalConstantFieldCover k E).hom c))
private local instance stageOriginalSmooth : SmoothOfRelativeDimension 1 (b ≫ c) :=
  inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (b ≫ c))

local notation "f" => U.genericExtensionMorphism Ω ≫ j
local notation "s" => AlgebraicGeometry.Scheme.genericExtensionMorphism (CategoryTheory.Comma.left
  (CategoryTheory.MorphismProperty.Comma.toComma W)) Ω ≫ jE
local notation "N" => constantCoverAbsoluteNormalizationIso k κ Ω c j E
local notation "t" =>
  (CategoryTheory.Iso.hom N) ≫ (AlgebraicGeometry.Scheme.Hom.fromNormalization s)
local notation "vE" => genericSourcePlaceEquiv cE jE p hp
local notation "center" => constantStageClosedPointOfOriginalFirst k κ Ω c j n

omit [IsAlgClosed κ] [IsLocallyNoetherian X] in
/-- Every actual ambient automorphism induces a model automorphism with
the original stage coefficient map and original covering projection. -/
private theorem constantStage_exists_deckIso :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsIntegral (W).left :=
      isIntegral_left_of_isConnected_finiteEtale W
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    let _ : Algebra K (W).left.functionField :=
      finiteEtaleFunctionFieldAlgebra W
    let _ : Algebra (W).left.functionField Ω :=
      constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let _ : IsScalarTower K (W).left.functionField Ω :=
      constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let _ : IsSepClosure (W).left.functionField Ω :=
      constantCover_isSepClosure k κ Ω (j ≫ c) E
    ∀ (σ : Gal(Ω/K)),
    ∃ d : Y ≅ Y, d.hom ≫ b = b ∧
      (p ≫ jE) ≫ d.hom =
        Spec.map (CommRingCat.ofHom (σ.restrictNormal L).toRingHom) ≫ (p ≫ jE) := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower stageIntegral
    stageConstantAlgebra stageConstantTower stageSourceDominant stageSourcePreimmersion
    originalStageFunctionFieldAlgebra stageSuppliedFunctionFieldAlgebra originalStageClosureTower
    stageSuppliedFunctionFieldClosure σ
  have openProjection : jE ≫ b = (W).hom ≫ j :=
    constantBaseChangeOpen_original k E c j
  have sourceProjection : p ≫ (W).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ p₀ :=
    constantStageGenericSource_original k κ Ω c j n
  have hsource : (p ≫ jE) ≫ b =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ (p₀ ≫ j) := by
    exact (Category.assoc p jE b).trans
      ((congrArg (fun morphism : (W).left ⟶ X => p ≫ morphism)
        openProjection).trans ((Category.assoc p (W).hom j).symm.trans
          ((congrArg (fun morphism : Spec (.of L) ⟶ U => morphism ≫ j)
            sourceProjection).trans (Category.assoc _ _ _))))
  have genericBase : (p₀ ≫ j) ≫ c =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
    (Category.assoc p₀ j c).trans (fromSpecStalk_genericPoint_comp_base (j ≫ c))
  have coefficientTower : CommRingCat.ofHom (algebraMap k K) ≫
      CommRingCat.ofHom (algebraMap K L) = CommRingCat.ofHom (algebraMap k L) := by
    apply CommRingCat.hom_ext
    exact (IsScalarTower.algebraMap_eq k K L).symm
  have hbase : (p ≫ jE) ≫ (b ≫ c) =
      Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    exact (Category.assoc (p ≫ jE) b c).symm.trans
      ((congrArg (fun morphism : Spec (.of L) ⟶ X => morphism ≫ c) hsource).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun morphism : Spec (.of K) ⟶ Spec (.of k) =>
            Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ morphism) genericBase).trans
              ((Spec.map_comp (CommRingCat.ofHom (algebraMap k K))
                (CommRingCat.ofHom (algebraMap K L))).symm.trans
                  (congrArg (fun coefficient : CommRingCat.of k ⟶ CommRingCat.of L =>
                    Spec.map coefficient) coefficientTower)))))
  have compactSourceDominant : @IsDominant (Spec (.of L)) Y (p ≫ jE) :=
    ⟨(integralOpenDominant jE).denseRange.comp stageSourceDominant.denseRange
      (jE).continuous⟩
  have compactSourcePreimmersion : @IsPreimmersion (Spec (.of L)) Y (p ≫ jE) :=
    @IsPreimmersion.comp _ _ _ p jE stageSourcePreimmersion
      (inferInstance : IsPreimmersion jE)
  have stageOriginalProper : IsProper (b ≫ c) := by
    let _ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
      (constantField_specMap_isFiniteEtale k E).toIsFinite
    exact inferInstanceAs (IsProper (b ≫ c))
  have compactOriginalSmooth : SmoothOfRelativeDimension 1 (b ≫ c) := by
    let _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
      (constantField_specMap_isFiniteEtale k E).toEtale
    let _ : SmoothOfRelativeDimension 0 b := inferInstance
    exact smoothOfRelativeDimension_comp 0 1 b c
  obtain ⟨d, hd, hdsource⟩ := @exists_sourceModelAutomorphism k L _ _ _ Y _
    (b ≫ c) stageOriginalProper compactOriginalSmooth (p ≫ jE)
    compactSourceDominant compactSourcePreimmersion
    hbase ((σ.restrictNormal L).restrictScalars k)
  refine ⟨d, ?_, hdsource⟩
  apply ext_of_isDominant_of_isSeparated c
    ((Category.assoc d.hom b c).trans hd) (p ≫ jE)
  have hcoeff : CommRingCat.ofHom (algebraMap K L) ≫
      CommRingCat.ofHom (σ.restrictNormal L).toRingHom =
        CommRingCat.ofHom (algebraMap K L) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact (σ.restrictNormal L).commutes
  let sourceDeckMap : Spec (.of L) ⟶ Spec (.of L) :=
    Spec.map (CommRingCat.ofHom (σ.restrictNormal L).toRingHom)
  let originalSourceMap : Spec (.of L) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K L))
  have sourceDeck : (p ≫ jE) ≫ d.hom = sourceDeckMap ≫ (p ≫ jE) := hdsource
  have deckProjection := congrArg
    (fun morphism : Spec (.of L) ⟶ Y => morphism ≫ b) sourceDeck
  have firstCoordinate : (p ≫ jE) ≫ (d.hom ≫ b) =
      sourceDeckMap ≫ ((p ≫ jE) ≫ b) :=
    (Category.assoc (p ≫ jE) d.hom b).symm.trans
      (deckProjection.trans (Category.assoc sourceDeckMap (p ≫ jE) b))
  have sourceTransport := congrArg
    (fun morphism : Spec (.of L) ⟶ X => sourceDeckMap ≫ morphism) hsource
  have coefficientCoordinate :
      sourceDeckMap ≫ originalSourceMap = originalSourceMap :=
    (Spec.map_comp (CommRingCat.ofHom (algebraMap K L))
      (CommRingCat.ofHom (σ.restrictNormal L).toRingHom)).symm.trans
        (congrArg (fun coefficient : CommRingCat.of K ⟶ CommRingCat.of L =>
          Spec.map coefficient) hcoeff)
  have fixedSource := congrArg
    (fun morphism : Spec (.of L) ⟶ Spec (.of K) => morphism ≫ (p₀ ≫ j))
    coefficientCoordinate
  exact firstCoordinate.trans (sourceTransport.trans
    ((Category.assoc sourceDeckMap originalSourceMap (p₀ ≫ j)).symm.trans
      (fixedSource.trans hsource.symm)))

omit [IsAlgClosed κ] [IsIntegral X] [IsNormalIntegral X] [IsProper c]
  [IsLocallyNoetherian X] [SmoothOfRelativeDimension 1 c] in
private theorem constantStageAbsoluteNormalization_center_conjugation :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsIntegral (W).left :=
      isIntegral_left_of_isConnected_finiteEtale W
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    let _ : Algebra K (W).left.functionField :=
      finiteEtaleFunctionFieldAlgebra W
    let _ : Algebra (W).left.functionField Ω :=
      constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let _ : IsScalarTower K (W).left.functionField Ω :=
      constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let _ : IsSepClosure (W).left.functionField Ω :=
      constantCover_isSepClosure k κ Ω (j ≫ c) E
    ∀ (σ : Gal(Ω/K)) (d : Y ≅ Y), d.hom ≫ b = b →
    (p ≫ jE) ≫ d.hom =
      Spec.map (CommRingCat.ofHom (σ.restrictNormal L).toRingHom) ≫ (p ≫ jE) →
    openGenericNormalizationEndomorphism j Ω σ ≫ t = t ≫ d.hom := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower stageIntegral
    stageConstantAlgebra stageConstantTower stageSourceDominant stageSourcePreimmersion
    originalStageFunctionFieldAlgebra stageSuppliedFunctionFieldAlgebra originalStageClosureTower
    stageSuppliedFunctionFieldClosure σ d hd hdsource
  have hstage : ξ L Ω ≫ (p ≫ jE) = s := by
    rw [← Category.assoc, constantDegreeStageGenericSource_extension]
  have hcoeff : CommRingCat.ofHom (σ.restrictNormal L).toRingHom ≫
      CommRingCat.ofHom (algebraMap L Ω) =
        CommRingCat.ofHom (algebraMap L Ω) ≫ CommRingCat.ofHom σ.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact σ.restrictNormal_commutes L
  have hs : s ≫ d.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ s := by
    calc
      s ≫ d.hom = ξ L Ω ≫ ((p ≫ jE) ≫ d.hom) := by
        rw [← hstage, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (ξ L Ω ≫ (p ≫ jE)) := by
        rw [hdsource, ← Category.assoc, ← Spec.map_comp, hcoeff,
          Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ s := by rw [hstage]
  have ht : (f).toNormalization ≫ t = s := by
    rw [← Category.assoc, toNormalization_constantCoverAbsoluteNormalizationIso,
      Scheme.Hom.toNormalization_fromNormalization]
  have htbase : t ≫ b = (f).fromNormalization :=
    (Category.assoc (N).hom (s).fromNormalization b).trans
      (constantCoverAbsoluteNormalizationIso_base k κ Ω c j E)
  have automorphismSource : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ f = f :=
    (Category.assoc _ (U.genericExtensionMorphism Ω) j).symm.trans
      (congrArg (fun morphism : Spec (.of Ω) ⟶ U => morphism ≫ j)
        (genericExtensionMorphism_specMap_algEquiv U Ω σ))
  have normalizationSource : (f).toNormalization ≫
      openGenericNormalizationEndomorphism j Ω σ =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (f).toNormalization :=
    Scheme.Hom.toNormalization_normalizationSourceMap f f
      (Spec.map (CommRingCat.ofHom σ.toRingHom)) automorphismSource
  have normalizationBase : openGenericNormalizationEndomorphism j Ω σ ≫
      (f).fromNormalization = (f).fromNormalization :=
    Scheme.Hom.normalizationSourceMap_fromNormalization f f
      (Spec.map (CommRingCat.ofHom σ.toRingHom)) automorphismSource
  apply Scheme.Hom.normalization.hom_ext f _ _ b
  · have firstSource : (f).toNormalization ≫
        (openGenericNormalizationEndomorphism j Ω σ ≫ t) =
          Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ s :=
      (Category.assoc (f).toNormalization
        (openGenericNormalizationEndomorphism j Ω σ) t).symm.trans
          ((congrArg (fun morphism : Spec (.of Ω) ⟶ (f).normalization => morphism ≫ t)
            normalizationSource).trans ((Category.assoc _ _ _).trans
              (congrArg (fun morphism : Spec (.of Ω) ⟶ Y =>
                Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ morphism) ht)))
    have secondSource : (f).toNormalization ≫ (t ≫ d.hom) =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ s :=
      (Category.assoc (f).toNormalization t d.hom).symm.trans
        ((congrArg (fun morphism : Spec (.of Ω) ⟶ Y => morphism ≫ d.hom) ht).trans hs)
    exact firstSource.trans secondSource.symm
  · exact (Category.assoc (openGenericNormalizationEndomorphism j Ω σ) t b).trans
      ((congrArg (fun morphism : (f).normalization ⟶ X =>
        openGenericNormalizationEndomorphism j Ω σ ≫ morphism) htbase).trans normalizationBase)
  · exact (Category.assoc t d.hom b).trans
      ((congrArg (fun morphism : Y ⟶ X => t ≫ morphism) hd).trans htbase)

omit [IsLocallyNoetherian X] in
/-- The literal place restriction by the actual stage automorphism is
the center action of the inverse original first-cover element. -/
theorem constantStageSourcePlace_conjugation :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsIntegral (W).left :=
      isIntegral_left_of_isConnected_finiteEtale W
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    let _ : Algebra K (W).left.functionField :=
      finiteEtaleFunctionFieldAlgebra W
    let _ : Algebra (W).left.functionField Ω :=
      constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let _ : IsScalarTower K (W).left.functionField Ω :=
      constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let _ : IsSepClosure (W).left.functionField Ω :=
      constantCover_isSepClosure k κ Ω (j ≫ c) E
    ∀ (σ : Gal(Ω/K)) (x : FirstCoverClosedPoint j Ω π),
    fieldIsoPlaceRestrict ((σ.restrictNormal L).restrictScalars k)
        ((vE (center x)).forgetConstants («K» := k)) =
      (vE (center (firstNormalizationGaloisMap Ω π σ⁻¹ • x))).forgetConstants
        («K» := k) := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower stageIntegral
    stageConstantAlgebra stageConstantTower stageSourceDominant stageSourcePreimmersion
    originalStageFunctionFieldAlgebra stageSuppliedFunctionFieldAlgebra originalStageClosureTower
    stageSuppliedFunctionFieldClosure σ x
  let _ : Algebra (W).left.functionField (SeparableClosure L) :=
    genericFieldSourceClosureAlgebra p (SeparableClosure L)
  let _ : IsSepClosure (W).left.functionField (SeparableClosure L) :=
    genericFieldSourceClosure_isSepClosure p (SeparableClosure L)
  obtain ⟨d, hd, hdsource⟩ := constantStage_exists_deckIso k κ Ω c j n σ
  have hcenter : finiteSourceClosedPoint d.hom (center x) =
      center (firstNormalizationGaloisMap Ω π σ⁻¹ • x) := by
    apply Subtype.ext
    change d.hom (firstCoverNormalizationBase _ _ _
        (constantStageCanonicalClosedPointEquiv k κ Ω c j n x).val) =
      firstCoverNormalizationBase _ _ _
        (constantStageCanonicalClosedPointEquiv k κ Ω c j n
          (firstNormalizationGaloisMap Ω π σ⁻¹ • x)).val
    rw [constantStageCanonicalClosedPointEquiv_base,
      constantStageCanonicalClosedPointEquiv_base]
    change d.hom (firstCoverNormalizationBase _ _ _
        (constantCoverFirstNormalizationPointEquiv k κ Ω c j E
          (constantDegreeOpenNormal k κ n).toOpenSubgroup rfl
          (constantDegreeGaloisEquiv k κ n)
          (constantDegreeGaloisEquiv_apply k κ n) x.val)) =
      firstCoverNormalizationBase _ _ _
        (constantCoverFirstNormalizationPointEquiv k κ Ω c j E
          (constantDegreeOpenNormal k κ n).toOpenSubgroup rfl
          (constantDegreeGaloisEquiv k κ n)
          (constantDegreeGaloisEquiv_apply k κ n)
          (firstNormalizationGaloisMap Ω π σ⁻¹ • x.val))
    obtain ⟨z, hz⟩ := Quotient.exists_rep x.val
    have representative : firstCoverNormalizationPointMk j Ω π z = x.val := hz
    let πE := arithmeticFundamentalGroupHom E κ
      (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c))
      ((W).left.genericExtensionMorphism Ω)
    let pointBase : FirstCoverNormalizationPoint j Ω π → Y := fun y =>
      firstCoverNormalizationBase jE Ω πE
        (constantCoverFirstNormalizationPointEquiv k κ Ω c j E
          (constantDegreeOpenNormal k κ n).toOpenSubgroup rfl
          (constantDegreeGaloisEquiv k κ n) (constantDegreeGaloisEquiv_apply k κ n) y)
    have baseCoordinate (w : (f).normalization) :
        pointBase (firstCoverNormalizationPointMk j Ω π w) = t w :=
      (congrArg (firstCoverNormalizationBase jE Ω πE)
        (constantCoverFirstNormalizationPointEquiv_mk k κ Ω c j E
          (constantDegreeOpenNormal k κ n).toOpenSubgroup rfl
          (constantDegreeGaloisEquiv k κ n) (constantDegreeGaloisEquiv_apply k κ n) w)).trans
        (firstCoverNormalizationBase_mk jE Ω πE ((N).hom w))
    have actionRepresentative :
        firstNormalizationGaloisMap Ω π σ⁻¹ • firstCoverNormalizationPointMk j Ω π z =
          firstCoverNormalizationPointMk j Ω π
            (openGenericNormalizationEndomorphism j Ω σ z) :=
      (firstCoverNormalizationPointAction_mk j Ω π σ⁻¹ z).trans
        (congrArg (fun τ : Gal(Ω/K) => firstCoverNormalizationPointMk j Ω π
          (openGenericNormalizationEndomorphism j Ω τ z)) (inv_inv σ))
    have sourceCoordinate : pointBase x.val = t z :=
      (congrArg pointBase representative.symm).trans (baseCoordinate z)
    have targetCoordinate :
        pointBase (firstNormalizationGaloisMap Ω π σ⁻¹ • x.val) =
          t (openGenericNormalizationEndomorphism j Ω σ z) :=
      (congrArg (fun y : FirstCoverNormalizationPoint j Ω π =>
        pointBase (firstNormalizationGaloisMap Ω π σ⁻¹ • y)) representative.symm).trans
        ((congrArg pointBase actionRepresentative).trans
          (baseCoordinate (openGenericNormalizationEndomorphism j Ω σ z)))
    have normalizationSquare : d.hom (t z) =
        t (openGenericNormalizationEndomorphism j Ω σ z) :=
      (congrArg (fun q : (f).normalization ⟶ Y => q z)
        (constantStageAbsoluteNormalization_center_conjugation
          k κ Ω c j n σ d hd hdsource)).symm
    exact (congrArg (fun y : Y => d.hom y) sourceCoordinate).trans
      (normalizationSquare.trans targetCoordinate.symm)
  have compactSourceDominant : @IsDominant (Spec (.of L)) Y (p ≫ jE) :=
    ⟨(integralOpenDominant jE).denseRange.comp stageSourceDominant.denseRange
      (jE).continuous⟩
  have compactSourcePreimmersion : @IsPreimmersion (Spec (.of L)) Y (p ≫ jE) :=
    @IsPreimmersion.comp _ _ _ p jE stageSourcePreimmersion
      (inferInstance : IsPreimmersion jE)
  have hplaces := sourcePlace_fieldIso cE cE
    (p ≫ jE) ((Category.assoc p jE cE).trans hp)
    (p ≫ jE) ((Category.assoc p jE cE).trans hp)
    ((σ.restrictNormal L).restrictScalars k) d hdsource (center x)
  change fieldIsoPlaceRestrict ((σ.restrictNormal L).restrictScalars k)
      ((vE (center x)).forgetConstants («K» := k)) =
    (vE (finiteSourceClosedPoint d.hom (center x))).forgetConstants («K» := k) at hplaces
  exact hplaces.trans (congrArg (fun y => (vE y).forgetConstants («K» := k)) hcenter)

end AnabelianGeometry.FiniteField.ArithmeticSection
