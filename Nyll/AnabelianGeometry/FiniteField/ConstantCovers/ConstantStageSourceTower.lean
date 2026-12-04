/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageBoundary
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFieldRange
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldGeometricCriterion
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedCoordinates
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantIntermediateInclusion
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSource
public import Nyll.EtaleFundamentalGroups.Inertia.SourcePlaceRestriction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.GeometricRestrictedRayTransitions
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionTowerOrder
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.AnabelianGeometry.WeightFiltration.MatchedGenericArithmeticCoefficient
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Continuous
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Actual generic sources and places in every constant-stage inclusion

The original arithmetic fiber comparison makes the selected lifts of
nested constant covers commute. Their literal function-field embeddings
in the same original closure therefore commute as well. The resulting
stage generic-source square uses the original intermediate-field inclusion.

At every closed point, the actual local-ring coefficient square identifies
place restriction. Both enlarged finite constant fields are forgotten to
the original base, so no artificial compatibility of independent scalar
coordinates is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open AlgebraicCurve EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open FunctionField FunctionField.RayClass

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- Geometric integrality supplies geometric connectedness in the public stage types. -/
local instance constantStageSourceTower_geometricallyIntegralConnected
    {K : Type} [Field K] {X : Scheme}
    (f : X ⟶ Spec (.of K)) [GeometricallyIntegral f] : GeometricallyConnected f := by
  constructor
  intro L instL v Z fst snd h
  have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral v fst snd h
  infer_instance

/-- The same ambient field extension detects a square of actual source morphisms. -/
private theorem genericSourceSquare_of_ambientExtension
    {F₁ F₂ Ω : Type} [Field F₁] [Field F₂] [Field Ω]
    [Algebra F₁ F₂] [Algebra F₁ Ω] [Algebra F₂ Ω] [IsScalarTower F₁ F₂ Ω]
    {X Y : Scheme}
    (p₁ : Spec (.of F₁) ⟶ X) (p₂ : Spec (.of F₂) ⟶ Y) (g : Y ⟶ X)
    (q₁ : Spec (.of Ω) ⟶ X) (q₂ : Spec (.of Ω) ⟶ Y)
    (h₁ : Spec.algebraMap F₁ Ω ≫ p₁ = q₁)
    (h₂ : Spec.algebraMap F₂ Ω ≫ p₂ = q₂) (hpoint : q₂ ≫ g = q₁) :
    p₂ ≫ g = Spec.algebraMap F₁ F₂ ≫ p₁ := by
  have : Surjective (Spec.algebraMap F₂ Ω) :=
    ⟨fun z => ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ z⟩⟩
  have : Epi (Spec.algebraMap F₂ Ω) := Flat.epi_of_flat_of_surjective _
  apply (cancel_epi (Spec.algebraMap F₂ Ω)).mp
  calc
    Spec.algebraMap F₂ Ω ≫ (p₂ ≫ g) =
        (Spec.algebraMap F₂ Ω ≫ p₂) ≫ g := (Category.assoc _ _ _).symm
    _ = q₂ ≫ g := congrArg (fun q => q ≫ g) h₂
    _ = q₁ := hpoint
    _ = Spec.algebraMap F₁ Ω ≫ p₁ := h₁.symm
    _ = (Spec.algebraMap F₂ Ω ≫ Spec.algebraMap F₁ F₂) ≫ p₁ :=
      congrArg (fun q => q ≫ p₁) (affineFieldSource_comp F₁ F₂ Ω).symm
    _ = Spec.algebraMap F₂ Ω ≫ (Spec.algebraMap F₁ F₂ ≫ p₁) := Category.assoc _ _ _

/-- The supplied generic points of two nested constant covers commute with their projection. -/
private theorem constantCoverGenericPoint_inclusion
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosed κ]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    [Algebra U.functionField Ω] [IsSepClosed Ω]
    (f : U ⟶ Spec (.of k)) [GeometricallyConnected f]
    (E F : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))]
    (hEF : E ≤ F) :
    let _ := constantCoverGenericFieldAlgebra k κ Ω f E
    let _ := constantCoverGenericFieldAlgebra k κ Ω f F
    ((pullback f).obj (originalConstantFieldCover k F)).left.genericExtensionMorphism Ω ≫
        constantIntermediatePullbackMap k κ E F hEF f =
      ((pullback f).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω := by
  intro firstAlgebra secondAlgebra
  exact
    (congrArg (fun q => q ≫ constantIntermediatePullbackMap k κ E F hEF f)
      (constantCover_genericPoint k κ Ω f F)).trans
      ((arithmeticConstantFieldLift_inclusion k κ E F hEF
        f (U.genericExtensionMorphism Ω)).trans
        (constantCover_genericPoint k κ Ω f E).symm)

section GenericSource

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (f : U ⟶ Spec (.of k)) [GeometricallyIntegral f]

variable [Algebra (RatFunc k) U.functionField]
  [let : Algebra k U.functionField := f.functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField]

local notation "K" => U.functionField

section DegreeSources

private local instance degreeSourceConstantsSpecEtale (n : ℕ) [NeZero n] :
    IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k
      (finiteConstantsInClosure k κ n).toIntermediateField))) := by
  have : FiniteDimensional k (finiteConstantsInClosure k κ n).toIntermediateField :=
    (finiteConstantsInClosure k κ n).finiteDimensional
  exact constantField_specMap_isFiniteEtale k _

/-- The actual degree-stage sources commute with the original constant and stage
inclusions inside the same ambient closure. -/
private theorem constantDegreeGenericSource_inclusion (n m : ℕ) [NeZero n] [NeZero m] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let E₁ := (finiteConstantsInClosure k κ n).toIntermediateField
    let E₂ := (finiteConstantsInClosure k κ m).toIntermediateField
    let F₁ := (fullConstantDegreeStage k K Ω n).toIntermediateField
    let F₂ := (fullConstantDegreeStage k K Ω m).toIntermediateField
    ∀ (hE : E₁ ≤ E₂) (hF : F₁ ≤ F₂),
    let : Algebra F₁ F₂ := (IntermediateField.inclusion hF).toRingHom.toAlgebra
    constantDegreeStageGenericSource k κ Ω f m ≫
        constantIntermediatePullbackMap k κ E₁ E₂ hE f =
      Spec.map (CommRingCat.ofHom (algebraMap F₁ F₂)) ≫
        constantDegreeStageGenericSource k κ Ω f n := by
  intro baseAlgebra closureAlgebra closureTower E₁ E₂ F₁ F₂ hE hF a12
  have : IsScalarTower F₁ F₂ Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let W₁ := (pullback f).obj (originalConstantFieldCover k E₁)
  let W₂ := (pullback f).obj (originalConstantFieldCover k E₂)
  let aKi : Algebra K W₁.left.functionField := finiteEtaleFunctionFieldAlgebra W₁
  let aKj : Algebra K W₂.left.functionField := finiteEtaleFunctionFieldAlgebra W₂
  let aiΩ := constantCoverGenericFieldAlgebra k κ Ω f E₁
  let ajΩ := constantCoverGenericFieldAlgebra k κ Ω f E₂
  have tiΩ := constantCover_genericField_isScalarTower k κ Ω f E₁
  have tjΩ := constantCover_genericField_isScalarTower k κ Ω f E₂
  let g := constantIntermediatePullbackMap k κ E₁ E₂ hE f
  have hpoint : W₂.left.genericExtensionMorphism Ω ≫ g =
      W₁.left.genericExtensionMorphism Ω :=
    constantCoverGenericPoint_inclusion k κ Ω f E₁ E₂ hE
  exact genericSourceSquare_of_ambientExtension
    (F₁ := F₁) (F₂ := F₂) (Ω := Ω)
    (constantDegreeStageGenericSource k κ Ω f n)
    (constantDegreeStageGenericSource k κ Ω f m) g
    (W₁.left.genericExtensionMorphism Ω) (W₂.left.genericExtensionMorphism Ω)
    (constantDegreeStageGenericSource_extension k κ Ω f n)
    (constantDegreeStageGenericSource_extension k κ Ω f m) hpoint

end DegreeSources

local notation "I" => GeometricArtinIndex k K Ω
local notation "L" => geometricArtinStageField k K Ω
local notation "E" =>
  fun i : I => (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ
    (FunctionField.RayClass.GeometricArtinIndex.degree i)))
local notation "W" =>
  fun i : I => (CategoryTheory.Functor.obj (pullback f)) (originalConstantFieldCover k (E i))

private local instance stageConstantsFiniteDimensional (i : I) : FiniteDimensional k (E i) :=
  (finiteConstantsInClosure k κ i.degree).finiteDimensional
private local instance stageConstantsSpecEtale (i : I) :
    IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k (E i)))) :=
  constantField_specMap_isFiniteEtale k (E i)

omit [IsSepClosure k κ] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [IsSepClosure U.functionField Ω] [GeometricallyIntegral f] in
/-- Every actual stage inclusion gives the literal inclusion of the
same finite constant fields in the common constant closure. -/
theorem constantStageConstants_le :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i j : I), i ≤ j →
    E i ≤ E j := by
  intro baseAlgebra closureAlgebra closureTower i j hij
  exact
    finiteConstantsInClosure_mono k κ ((fullConstantDegreeStage_le_iff k K Ω).mp hij)

local notation "hc" => constantStageConstants_le k κ Ω f

/-- The actual stage generic sources commute with every original
intermediate-field inclusion and the original nested constant-cover map. -/
theorem constantStageGenericSource_tower :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i j : I) (hij : i ≤ j),
    let : Algebra (L i) (L j) := (IntermediateField.inclusion hij).toRingHom.toAlgebra
    constantDegreeStageGenericSource k κ Ω f j.degree ≫
        constantIntermediatePullbackMap k κ (E i) (E j) (hc i j hij) f =
      Spec.map (CommRingCat.ofHom (algebraMap (L i) (L j))) ≫
        constantDegreeStageGenericSource k κ Ω f i.degree := by
  intro baseAlgebra closureAlgebra closureTower i j hij aij
  exact constantDegreeGenericSource_inclusion k κ Ω f i.degree j.degree (hc i j hij) hij

end GenericSource

section ClosedPlaces

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]

/-- The original nonempty open curve remains geometrically integral over the base. -/
local instance constantStageSourceTower_openGeometricallyIntegral :
    GeometricallyIntegral (j ≫ c) := by
  have : Surjective (j ≫ c) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j c
variable [Algebra (RatFunc k) U.functionField]
  [let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField]

local notation "K" => U.functionField
local notation "I" => GeometricArtinIndex k K Ω
local notation "L" => geometricArtinStageField k K Ω
local notation "E" =>
  fun i : I => (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ
    (FunctionField.RayClass.GeometricArtinIndex.degree i)))
local notation "Y" => fun i : I => constantBaseChangeCompactification k (E i) c
local notation "cE" => fun i : I => constantBaseChangeCompactificationStructure k (E i) c
local notation "jE" => fun i : I => constantBaseChangeOpen k (E i) c j
local notation "p" => fun i : I => constantDegreeStageGenericSource k κ Ω (j ≫ c)
  (FunctionField.RayClass.GeometricArtinIndex.degree i)

private local instance constantsFiniteDimensional (i : I) : FiniteDimensional k (E i) :=
  (finiteConstantsInClosure k κ i.degree).finiteDimensional
private local instance constantsFinite (i : I) : Finite (E i) :=
  finite_finiteConstantsInClosure k κ i.degree
private local instance constantsSpecEtale (i : I) :
    IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k (E i)))) :=
  constantField_specMap_isFiniteEtale k (E i)
/-- Each actual constant-stage compactification retains relative dimension one. -/
local instance constantStageSourceTower_compactSmooth (i : I) :
    SmoothOfRelativeDimension 1 (cE i) :=
  inferInstanceAs (SmoothOfRelativeDimension 1
    (Limits.pullback.fst (originalConstantFieldCover k (E i)).hom c))
private local instance integralOpenDominant
    {S T : Scheme} [IsIntegral S] [IsIntegral T] (i : S ⟶ T) [IsOpenImmersion i] :
    IsDominant i := ⟨i.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace i⟩

local notation "hp" => fun i : I => constantStageGenericSource_base k κ Ω c j
  (FunctionField.RayClass.GeometricArtinIndex.degree i)
local notation "v" => fun i : I => genericSourcePlaceEquiv (cE i) (jE i) (p i) (hp i)

/-- The original projection between the actual compactified constant
stages, with its coefficient inclusion supplied by the original stage order. -/
def constantStageCompactificationProjection :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i l : I), i ≤ l →
    (Y l ⟶ Y i) := by
  intro baseAlgebra closureAlgebra closureTower i l hil
  exact
    constantIntermediatePullbackMap k κ (E i) (E l)
        (constantStageConstants_le k κ Ω (j ≫ c) i l hil) c

instance constantStageCompactificationProjection_isFiniteEtale :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i l : I) (hil : i ≤ l),
    IsFiniteEtale (constantStageCompactificationProjection k κ Ω c j i l hil) := by
  intro baseAlgebra closureAlgebra closureTower i l hil
  exact
    inferInstanceAs (IsFiniteEtale (constantIntermediatePullbackMap k κ (E i) (E l)
        (constantStageConstants_le k κ Ω (j ≫ c) i l hil) c))

omit [IsLocallyNoetherian X] in
/-- At every original closed point, the actual stage-source place
restricts to the place of the actual projected point. -/
theorem constantStageSourcePlace_restrict_tower :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : ∀ i : I, Algebra (E i) (L i) :=
      fun i => constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) i.degree
    let _ : ∀ i : I, IsScalarTower k (E i) (L i) :=
      fun i => constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) i.degree
    let _ : ∀ i : I, IsDominant (p i) :=
      fun i => constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) i.degree
    let _ : ∀ i : I, IsPreimmersion (p i) :=
      fun i => constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) i.degree
    ∀ (i l : I) (hil : i ≤ l)
        (y : closedPoints (Y l)),
    let _ : Algebra (E i) (fullConstantDegreeStage k K Ω i.degree).toIntermediateField :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) i.degree
    let _ : Algebra (E l) (fullConstantDegreeStage k K Ω l.degree).toIntermediateField :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) l.degree
    let _ : IsScalarTower k (E i)
        (fullConstantDegreeStage k K Ω i.degree).toIntermediateField :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) i.degree
    let _ : IsScalarTower k (E l)
        (fullConstantDegreeStage k K Ω l.degree).toIntermediateField :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) l.degree
    geometricArtinStagePlaceRestrict k K Ω i l hil
        ((genericSourcePlaceEquiv
          (constantBaseChangeCompactificationStructure k (E l) c)
          (constantBaseChangeOpen k (E l) c j)
          (constantDegreeStageGenericSource k κ Ω (j ≫ c) l.degree)
          (constantStageGenericSource_base k κ Ω c j l.degree) y).forgetConstants («K» := k)) =
      (genericSourcePlaceEquiv
        (constantBaseChangeCompactificationStructure k (E i) c)
        (constantBaseChangeOpen k (E i) c j)
        (constantDegreeStageGenericSource k κ Ω (j ≫ c) i.degree)
        (constantStageGenericSource_base k κ Ω c j i.degree)
        (finiteSourceClosedPoint
          (constantStageCompactificationProjection k κ Ω c j i l hil) y)).forgetConstants
            («K» := k) := by
  intro baseAlgebra closureAlgebra closureTower sourceConstants sourceConstantsTower
    sourceDominant sourcePreimmersion i l hil y stageConstantsI stageConstantsL
    stageConstantsTowerI stageConstantsTowerL
  let : Algebra (L i) (L l) := (IntermediateField.inclusion hil).toRingHom.toAlgebra
  have : IsScalarTower K (L i) (L l) :=
    IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
  have : IsScalarTower k (L i) (L l) :=
    IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
  have : FiniteDimensional (L i) (L l) := FiniteDimensional.right K (L i) (L l)
  let b := constantStageCompactificationProjection k κ Ω c j i l hil
  have hsource : (p l ≫ jE l) ≫ b =
      Spec.map (CommRingCat.ofHom (algebraMap (L i) (L l))) ≫ (p i ≫ jE i) := by
    have openSquare := constantIntermediatePullbackMap_open k κ (E i) (E l)
      (constantStageConstants_le k κ Ω (j ≫ c) i l hil) c j
    have sourceSquare := constantStageGenericSource_tower k κ Ω (j ≫ c) i l hil
    have openTransport := congrArg (fun q => p l ≫ q) openSquare
    have sourceTransport := congrArg (fun q => q ≫ jE i) sourceSquare
    dsimp (config := { instances := true }) only
      [baseAlgebra] at openTransport sourceTransport ⊢
    exact (Category.assoc (p l) (jE l) b).trans
      (openTransport.trans ((Category.assoc _ _ _).symm.trans
        (sourceTransport.trans (Category.assoc _ _ _))))
  have compactSourceDominantI :
      @IsDominant (Spec (.of (L i))) (Y i) (p i ≫ jE i) :=
    ⟨(integralOpenDominant (jE i)).denseRange.comp
      (sourceDominant i).denseRange (jE i).continuous⟩
  have compactSourceDominantL :
      @IsDominant (Spec (.of (L l))) (Y l) (p l ≫ jE l) :=
    ⟨(integralOpenDominant (jE l)).denseRange.comp
      (sourceDominant l).denseRange (jE l).continuous⟩
  have compactSourcePreimmersionI :
      @IsPreimmersion (Spec (.of (L i))) (Y i) (p i ≫ jE i) :=
    @IsPreimmersion.comp _ _ _ (p i) (jE i)
      (sourcePreimmersion i) (inferInstance : IsPreimmersion (jE i))
  have compactSourcePreimmersionL :
      @IsPreimmersion (Spec (.of (L l))) (Y l) (p l ≫ jE l) :=
    @IsPreimmersion.comp _ _ _ (p l) (jE l)
      (sourcePreimmersion l) (inferInstance : IsPreimmersion (jE l))
  exact closedPointSourcePlace_restrict_forgetBothConstants
    (k := k) (E₁ := E i) (E₂ := E l) (F := L i) («L» := L l)
    (cE i) (cE l) (p i ≫ jE i) ((Category.assoc _ _ _).trans (hp i))
    (p l ≫ jE l) ((Category.assoc _ _ _).trans (hp l)) b hsource y

end ClosedPlaces

end AnabelianGeometry.FiniteField.ArithmeticSection
