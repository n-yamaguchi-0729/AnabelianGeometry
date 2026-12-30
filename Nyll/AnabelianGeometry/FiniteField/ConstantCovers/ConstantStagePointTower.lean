/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStagePointCoordinates
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageSourceTower
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFieldRange
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverGeometricity
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationPoints
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionTower
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantIntermediateInclusion
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceClosure
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-!
# The centers of the same original first-cover point at all constant stages

The two maps from the original absolute normalization to a smaller constant
stage have the same original generic source and the same finite map to the
original compactification. Uniqueness in the original normalization universal
property identifies them. This proves compatibility of the actual stage
centers, including their native closure coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian FunctionField

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] genericCompositeQuasiCompact genericCompositeQuasiSeparated

attribute [local instance] AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]

/-- The original nonempty open curve is geometrically integral over the same base. -/
local instance constantStagePointTower_openGeometricallyIntegral :
    GeometricallyIntegral (j ≫ c) := by
  have : Surjective (j ≫ c) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j c

local instance constantStagePointTower_openGeometricallyConnected :
    GeometricallyConnected (j ≫ c) := by
  have h := constantStagePointTower_openGeometricallyIntegral
    (k := k) (c := c) (j := j)
  have : GeometricallyIrreducible (j ≫ c) :=
    (GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible.le _ _ _ h).2
  exact GeometricallyIrreducible.geometricallyConnected (j ≫ c)

variable [Algebra (RatFunc k) U.functionField]
  [let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField]

local notation "K" => U.functionField
local notation "I" => FunctionField.RayClass.GeometricArtinIndex k K Ω
local notation "E" =>
  fun i : I => (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ
    (FunctionField.RayClass.GeometricArtinIndex.degree i)))
local notation "W" =>
  fun i : I => (CategoryTheory.Functor.obj (pullback (j ≫ c))) (originalConstantFieldCover k (E i))
local notation "jE" => fun i : I => constantBaseChangeOpen k (E i) c j

local notation "f" => U.genericExtensionMorphism Ω ≫ j
local notation "s" => fun i : I => AlgebraicGeometry.Scheme.genericExtensionMorphism
  (CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma (W i))) Ω ≫ jE i
local notation "N" => fun i : I => constantCoverAbsoluteNormalizationIso k κ Ω c j (E i)
local notation "b" => fun i : I =>
  Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (E i)))) c
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

omit [IsAlgClosed κ] [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [IsProper c] [SmoothOfRelativeDimension 1 c] in
/-- The two literal centers on a smaller constant cover agree already
as morphisms from the original absolute normalization. -/
theorem constantStageAbsoluteNormalization_center_tower :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : ∀ (i : I),
        FiniteDimensional k (E i) :=
      fun i =>
        (finiteConstantsInClosure k κ i.degree).finiteDimensional
    let _ : ∀ (i : I),
        Finite (E i) :=
      fun i =>
        finite_finiteConstantsInClosure k κ i.degree
    let _ : ∀ (i : I),
        IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k (E i)))) :=
      fun i =>
        constantField_specMap_isFiniteEtale k (E i)
    let _ : ∀ (i : I),
        IsSepClosure (E i) κ :=
      fun i =>
        ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k (E i) κ⟩
    let _ : ∀ (i : I),
        IsIntegral (W i).left :=
      fun i =>
        isIntegral_left_of_isConnected_finiteEtale (W i)
    let _ : ∀ (i : I),
        Algebra K (W i).left.functionField :=
      fun i =>
        finiteEtaleFunctionFieldAlgebra (W i)
    let _ : ∀ (i : I),
        Algebra (W i).left.functionField Ω :=
      fun i =>
        constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) (E i)
    let _ : ∀ (i : I),
        IsScalarTower K (W i).left.functionField Ω :=
      fun i =>
        constantCover_genericField_isScalarTower k κ Ω (j ≫ c) (E i)
    let _ : ∀ (i : I),
        IsSepClosure (W i).left.functionField Ω :=
      fun i =>
        constantCover_isSepClosure k κ Ω (j ≫ c) (E i)
    ∀ (i l : I) (hil : i ≤ l),
    (N l).hom ≫ (s l).fromNormalization ≫
        constantStageCompactificationProjection k κ Ω c j i l hil =
      (N i).hom ≫ (s i).fromNormalization := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower
    constantsFiniteDimensional constantsFinite constantsSpecEtale constantsSepClosure
    stageIntegral stageFunctionFieldAlgebra stageSuppliedAlgebra stageSuppliedTower
    stageSuppliedClosure i l hil
  let d := constantStageCompactificationProjection k κ Ω c j i l hil
  have hpoint : s l ≫ d = s i := by
    change ((W l).left.genericExtensionMorphism Ω ≫ jE l) ≫
      constantIntermediatePullbackMap k κ (E i) (E l)
        (constantStageConstants_le k κ Ω (j ≫ c) i l hil) c = _
    rw [Category.assoc, constantIntermediatePullbackMap_open, ← Category.assoc]
    have hsource : (W l).left.genericExtensionMorphism Ω ≫
        constantIntermediatePullbackMap k κ (E i) (E l)
          (constantStageConstants_le k κ Ω (j ≫ c) i l hil) (j ≫ c) =
        (W i).left.genericExtensionMorphism Ω := by
      rw [constantCover_genericPoint, constantCover_genericPoint]
      exact arithmeticConstantFieldLift_inclusion k κ (E i) (E l)
        (constantStageConstants_le k κ Ω (j ≫ c) i l hil)
        (j ≫ c) (U.genericExtensionMorphism Ω)
    rw [hsource]
  apply Scheme.Hom.normalization.hom_ext f _ _ (b i)
  · calc
      (f).toNormalization ≫ ((N l).hom ≫ (s l).fromNormalization ≫ d) =
          s l ≫ d := by
        rw [← Category.assoc, toNormalization_constantCoverAbsoluteNormalizationIso,
          ← Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
      _ = s i := hpoint
      _ = (f).toNormalization ≫ ((N i).hom ≫ (s i).fromNormalization) := by
        rw [← Category.assoc, toNormalization_constantCoverAbsoluteNormalizationIso,
          Scheme.Hom.toNormalization_fromNormalization]
  · have projectionBase : d ≫ b i = b l :=
      constantIntermediatePullbackMap_snd k κ (E i) (E l)
        (constantStageConstants_le k κ Ω (j ≫ c) i l hil) c
    have normalizationBase : (N l).hom ≫ (s l).fromNormalization ≫ b l =
        (f).fromNormalization :=
      constantCoverAbsoluteNormalizationIso_base k κ Ω c j (E l)
    have projectedNormalization :=
      (Category.assoc (s l).fromNormalization d (b i)).trans
        (congrArg (fun morphism => (s l).fromNormalization ≫ morphism) projectionBase)
    have projectedSource :=
      congrArg (fun morphism => (N l).hom ≫ morphism) projectedNormalization
    exact (Category.assoc (N l).hom ((s l).fromNormalization ≫ d) (b i)).trans
      (projectedSource.trans normalizationBase)
  · exact constantCoverAbsoluteNormalizationIso_base k κ Ω c j (E i)

omit [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [IsProper c]
    [SmoothOfRelativeDimension 1 c] in
/-- The native centers of the same original first-cover point commute
with every actual constant-stage projection. -/
theorem constantStageClosedPointOfOriginalFirst_project :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i l : I) (hil : i ≤ l) (x : FirstCoverClosedPoint j Ω π),
    finiteSourceClosedPoint (constantStageCompactificationProjection k κ Ω c j i l hil)
        (constantStageClosedPointOfOriginalFirst k κ Ω c j l.degree x) =
      constantStageClosedPointOfOriginalFirst k κ Ω c j i.degree x := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower i l hil x
  let _ : ∀ (i : I),
      FiniteDimensional k (E i) :=
    fun i =>
      (finiteConstantsInClosure k κ i.degree).finiteDimensional
  let _ : ∀ (i : I),
      Finite (E i) :=
    fun i =>
      finite_finiteConstantsInClosure k κ i.degree
  let _ : ∀ (i : I),
      IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k (E i)))) :=
    fun i =>
      constantField_specMap_isFiniteEtale k (E i)
  let _ : ∀ (i : I),
      IsSepClosure (E i) κ :=
    fun i =>
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k (E i) κ⟩
  have : ∀ i : I, PreGaloisCategory.IsConnected (W i) :=
    fun i => constantCover_isConnected k (E i) (j ≫ c)
  let _ : ∀ (i : I),
      IsIntegral (W i).left :=
    fun i =>
      isIntegral_left_of_isConnected_finiteEtale (W i)
  let _ : ∀ (i : I),
      Algebra K (W i).left.functionField :=
    fun i =>
      finiteEtaleFunctionFieldAlgebra (W i)
  let _ : ∀ (i : I),
      Algebra (W i).left.functionField Ω :=
    fun i =>
      constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) (E i)
  let _ : ∀ (i : I),
      IsScalarTower K (W i).left.functionField Ω :=
    fun i =>
      constantCover_genericField_isScalarTower k κ Ω (j ≫ c) (E i)
  let _ : ∀ (i : I),
      IsSepClosure (W i).left.functionField Ω :=
    fun i =>
      constantCover_isSepClosure k κ Ω (j ≫ c) (E i)
  let _ : ∀ (i : I),
      IsDominant (constantDegreeStageGenericSource k κ Ω (j ≫ c) i.degree) :=
    fun i => constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) i.degree
  let _ : ∀ (i : I),
      IsPreimmersion (constantDegreeStageGenericSource k κ Ω (j ≫ c) i.degree) :=
    fun i => constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) i.degree
  let _ : ∀ (i : I),
      Algebra (W i).left.functionField
        (SeparableClosure (fullConstantDegreeStage k K Ω i.degree).toIntermediateField) :=
    fun i => genericFieldSourceClosureAlgebra
      (constantDegreeStageGenericSource k κ Ω (j ≫ c) i.degree)
      (SeparableClosure (fullConstantDegreeStage k K Ω i.degree).toIntermediateField)
  let _ : ∀ (i : I),
      IsSepClosure (W i).left.functionField
        (SeparableClosure (fullConstantDegreeStage k K Ω i.degree).toIntermediateField) :=
    fun i => genericFieldSourceClosure_isSepClosure
      (constantDegreeStageGenericSource k κ Ω (j ≫ c) i.degree)
      (SeparableClosure (fullConstantDegreeStage k K Ω i.degree).toIntermediateField)
  apply Subtype.ext
  change constantStageCompactificationProjection k κ Ω c j i l hil
      (firstCoverNormalizationBase _ _ _
        (constantStageCanonicalClosedPointEquiv k κ Ω c j l.degree x).val) =
    firstCoverNormalizationBase _ _ _
      (constantStageCanonicalClosedPointEquiv k κ Ω c j i.degree x).val
  have nativeBaseL := constantStageCanonicalClosedPointEquiv_base k κ Ω c j l.degree x
  have nativeBaseI := constantStageCanonicalClosedPointEquiv_base k κ Ω c j i.degree x
  rw [nativeBaseL, nativeBaseI]
  change constantStageCompactificationProjection k κ Ω c j i l hil
      (firstCoverNormalizationBase _ _ _
        (constantCoverFirstNormalizationPointEquiv k κ Ω c j (E l)
          (constantDegreeOpenNormal k κ l.degree).toOpenSubgroup rfl
          (constantDegreeGaloisEquiv k κ l.degree)
          (constantDegreeGaloisEquiv_apply k κ l.degree) x.val)) =
    firstCoverNormalizationBase _ _ _
      (constantCoverFirstNormalizationPointEquiv k κ Ω c j (E i)
        (constantDegreeOpenNormal k κ i.degree).toOpenSubgroup rfl
        (constantDegreeGaloisEquiv k κ i.degree)
        (constantDegreeGaloisEquiv_apply k κ i.degree) x.val)
  obtain ⟨z, hz⟩ := Quotient.exists_rep x.val
  have representative : firstCoverNormalizationPointMk j Ω π z = x.val := hz
  have comparisonL := constantCoverFirstNormalizationPointEquiv_mk k κ Ω c j (E l)
    (constantDegreeOpenNormal k κ l.degree).toOpenSubgroup rfl
    (constantDegreeGaloisEquiv k κ l.degree)
    (constantDegreeGaloisEquiv_apply k κ l.degree) z
  have comparisonI := constantCoverFirstNormalizationPointEquiv_mk k κ Ω c j (E i)
    (constantDegreeOpenNormal k κ i.degree).toOpenSubgroup rfl
    (constantDegreeGaloisEquiv k κ i.degree)
    (constantDegreeGaloisEquiv_apply k κ i.degree) z
  have baseL := firstCoverNormalizationBase_mk (U := (W l).left) (jE l) Ω
    (arithmeticFundamentalGroupHom (E l) κ
      (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k (E l)))) (j ≫ c))
      ((W l).left.genericExtensionMorphism Ω)) ((N l).hom z)
  have baseI := firstCoverNormalizationBase_mk (U := (W i).left) (jE i) Ω
    (arithmeticFundamentalGroupHom (E i) κ
      (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k (E i)))) (j ≫ c))
      ((W i).left.genericExtensionMorphism Ω)) ((N i).hom z)
  rw [← representative, comparisonL, comparisonI, baseL, baseI]
  exact congrArg (fun morphism => morphism z)
    (constantStageAbsoluteNormalization_center_tower k κ Ω c j i l hil)

end AnabelianGeometry.FiniteField.ArithmeticSection
