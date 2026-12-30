/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedCoordinates
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ClosedPointConstantNaturality
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.SourceClosurePointCoordinates
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedBasePointReconstruction
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverQuotients
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverQuotients
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNativeArtinTransfer
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Logic.Function.Basic
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationPoints
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverGeometricity
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedClosedPointReconstruction
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Algebra.Group.Action.Defs

/-!
# The original point coordinates on each actual native constant stage

The common absolute normalization first identifies the original points with
the selected constant cover. The specified native closure equivalence then
identifies those points with the canonical generic coordinates used by native
ray reconstruction. The group comparison retains the same original covering
inclusion, so no independently chosen constant-cover marking is substituted.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma FunctionField

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] GeometricallyIrreducible.geometricallyConnected
  constantCover_isConnected finite_finiteConstantsInClosure constantField_specMap_isFiniteEtale
  constantStageConstants_isSepClosure

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C U : Scheme} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : C ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyIntegral (j ≫ c)]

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
local notation "fE" => Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)
local notation "jE" => constantBaseChangeOpen k E c j
local notation "p" => constantDegreeStageGenericSource k κ Ω (j ≫ c) n
local notation "G" => (OpenNormalSubgroup.toOpenSubgroup (constantDegreeOpenNormal k κ n))
local notation "a" => constantDegreeGaloisEquiv k κ n
local notation "ha" => constantDegreeGaloisEquiv_apply k κ n

local instance constantStagePointCoordinates_constantsFiniteDimensional : FiniteDimensional k E :=
  (finiteConstantsInClosure k κ n).finiteDimensional

local notation "originalGenericPoint" => U.genericExtensionMorphism Ω
local notation "y" => arithmeticConstantFieldLift k E κ (j ≫ c) originalGenericPoint
local notation "s" => ξ L (SeparableClosure L) ≫ p
local notation "t" => ξ L Ω ≫ p
local notation "suppliedGenericPoint" => AlgebraicGeometry.Scheme.genericExtensionMorphism
  (CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma W)) Ω
local notation "z₀" => AlgebraicGeometry.Scheme.genericExtensionMorphism (CategoryTheory.Comma.left
  (CategoryTheory.MorphismProperty.Comma.toComma W)) (SeparableClosure L)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) originalGenericPoint
local notation "πN" => arithmeticFundamentalGroupHom E κ fE s
local notation "πC" => arithmeticFundamentalGroupHom E κ fE z₀
local notation "πΩ" => arithmeticFundamentalGroupHom E κ fE suppliedGenericPoint
local notation "eΩ" => IsSepClosure.equiv L (SeparableClosure L) Ω
local notation "hpoint" => constantDegreeStageGenericSource_extension k κ Ω (j ≫ c) n
local notation "Q" => sourceClosureCanonicalFirstEquiv p hpoint eΩ E κ fE
local notation "A" => sourceGenericPointFirstEquiv p E κ fE
local notation "D" => sourceSuppliedCanonicalFirstEquiv p hpoint eΩ E κ fE
local notation "φ" => constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G rfl a ha
local notation "φselected" =>
  constantCoverFirstQuotientEquiv k κ E (j ≫ c) originalGenericPoint G rfl a ha
local notation "AX" => sourceClosureClosedPointEquiv p hpoint eΩ E κ fE jE
local notation "EX" => constantCoverClosedPointEquiv k κ Ω c j E G rfl a ha

/-- The canonical native first quotient is the actual original
arithmetic inverse-image subgroup, through the specified closure coordinates. -/
def constantStageCanonicalFirstPreimageEquiv :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsIntegral (W).left :=
      isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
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
    let _ :
        Algebra (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosureAlgebra p (SeparableClosure L)
    let _ :
        IsSepClosure (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosure_isSepClosure p (SeparableClosure L)
    ArithmeticFirstQuotient (πC).toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticFirstProjection π) G := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower stageIntegral
    stageSuppliedSepClosure stageSourceDominant stageSourcePreimmersion
    originalStageFunctionFieldAlgebra stageSuppliedFunctionFieldAlgebra originalStageClosureTower
    stageSuppliedFunctionFieldClosure stageNativeFunctionFieldAlgebra
    stageNativeFunctionFieldClosure
  exact
    (Q).trans φ

local notation "ψ" => constantStageCanonicalFirstPreimageEquiv k κ Ω c j n

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c]
    [IsOpenImmersion j] in
/-- The canonical point coordinate and the actual native stage coordinate
give the same original full first inclusion on every element. -/
theorem constantStageCanonicalFirstPreimageEquiv_native :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsIntegral (W).left :=
      isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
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
    let _ :
        Algebra (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosureAlgebra p (SeparableClosure L)
    let _ :
        IsSepClosure (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosure_isSepClosure p (SeparableClosure L)
    ∀ (g : ArithmeticFirstQuotient (πN).toMonoidHom.ker),
    ψ (A g) = φselected (constantStageSourceFirstEquiv k κ Ω (j ≫ c) n g) := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower stageIntegral
    stageSuppliedSepClosure stageSourceDominant stageSourcePreimmersion
    originalStageFunctionFieldAlgebra stageSuppliedFunctionFieldAlgebra originalStageClosureTower
    stageSuppliedFunctionFieldClosure stageNativeFunctionFieldAlgebra
    stageNativeFunctionFieldClosure
  refine (QuotientGroup.mk'_surjective
    (arithmeticFirstKernel (πN).toMonoidHom.ker)).forall.mpr ?_
  intro b
  let δ : π₁ᵉᵗ(t) := fieldSourceClosureGroupEquiv p eΩ b
  change φ (D ((A).symm (A (arithmeticFirstMk (πN).toMonoidHom.ker b)))) = _
  apply Subtype.ext
  have canonicalCoordinate := congrArg
    (fun q : ArithmeticFirstQuotient (πN).toMonoidHom.ker => (φ (D q)).val)
    ((A).symm_apply_apply (arithmeticFirstMk (πN).toMonoidHom.ker b))
  have suppliedRepresentative := congrArg
    (fun q : ArithmeticFirstQuotient (πΩ).toMonoidHom.ker => (φ q).val)
    (sourceSuppliedCanonicalFirstEquiv_mk p hpoint eΩ E κ fE b)
  have selectedRepresentative := congrArg
    (fun q : ArithmeticFirstQuotient
      (arithmeticFundamentalGroupHom E κ fE y).toMonoidHom.ker => (φselected q).val)
    (constantStageSourceFirstEquiv_mk k κ Ω (j ≫ c) n b)
  have genericCoverCoordinate := constantCoverGenericFirstQuotientEquiv_apply_mk
    k κ Ω (j ≫ c) E G rfl a ha (sourceSuppliedCanonicalGroupEquiv p hpoint eΩ b)
  have selectedCoverCoordinate := constantCoverFirstQuotientEquiv_apply_mk
    k κ E (j ≫ c) originalGenericPoint G rfl a ha
    (constantStageSourceGroupEquiv k κ Ω (j ≫ c) n b)
  have genericPointCoordinate := pointedFundamentalGroupHom_transport_source
    (W).hom originalGenericPoint hpoint
    (constantDegreeStageGenericSource_extension_comp k κ Ω (j ≫ c) n)
    (constantCover_genericPoint_comp k κ Ω (j ≫ c) E) δ
  have selectedPointCoordinate := pointedFundamentalGroupHom_transport_source
    (W).hom originalGenericPoint (constantStageSuppliedPoint_eq_selected k κ Ω (j ≫ c) n)
    (constantDegreeStageGenericSource_extension_comp k κ Ω (j ≫ c) n)
    (arithmeticConstantFieldLift_comp k E κ (j ≫ c) originalGenericPoint) δ
  have pointedCoordinate := genericPointCoordinate.trans selectedPointCoordinate.symm
  have originalRepresentative := congrArg
    (arithmeticFirstMk (π).toMonoidHom.ker) pointedCoordinate
  have canonicalRepresentative := canonicalCoordinate.trans suppliedRepresentative
  have canonicalOriginal := canonicalRepresentative.trans genericCoverCoordinate
  have selectedOriginal := selectedRepresentative.trans selectedCoverCoordinate
  exact canonicalOriginal.trans (originalRepresentative.trans selectedOriginal.symm)

/-- The original common-source normalization points in the canonical
native closure coordinates used by the actual stage reconstruction. -/
def constantStageCanonicalClosedPointEquiv :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsIntegral (W).left :=
      isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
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
    let _ :
        Algebra (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosureAlgebra p (SeparableClosure L)
    let _ :
        IsSepClosure (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosure_isSepClosure p (SeparableClosure L)
    FirstCoverClosedPoint j Ω π ≃ FirstCoverClosedPoint jE (SeparableClosure L) πC := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower stageIntegral
    stageSuppliedSepClosure stageSourceDominant stageSourcePreimmersion
    originalStageFunctionFieldAlgebra stageSuppliedFunctionFieldAlgebra originalStageClosureTower
    stageSuppliedFunctionFieldClosure stageNativeFunctionFieldAlgebra
    stageNativeFunctionFieldClosure
  exact
    (EX).trans (AX).symm

local notation "B" => constantStageCanonicalClosedPointEquiv k κ Ω c j n

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- The original point action is retained through the actual full first
inclusion of the same native constant stage. -/
theorem constantStageCanonicalClosedPointEquiv_smul :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsIntegral (W).left :=
      isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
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
    let _ :
        Algebra (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosureAlgebra p (SeparableClosure L)
    let _ :
        IsSepClosure (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosure_isSepClosure p (SeparableClosure L)
    let _ : MulAction (ArithmeticFirstQuotient (πC).toMonoidHom.ker)
        (FirstCoverClosedPoint (U := (W).left) jE (SeparableClosure L) πC) :=
      firstCoverClosedPointAction (U := (W).left) jE (SeparableClosure L) πC
    let B₀ : FirstCoverClosedPoint j Ω π ≃
        FirstCoverClosedPoint (U := (W).left) jE (SeparableClosure L) πC := B
    ∀ (g : ArithmeticFirstQuotient (πC).toMonoidHom.ker)
    (x : FirstCoverClosedPoint j Ω π),
    B₀ ((ψ g : ArithmeticFirstQuotient (π).toMonoidHom.ker) • x) = g • B₀ x := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower stageIntegral
    stageSuppliedSepClosure stageSourceDominant stageSourcePreimmersion
    originalStageFunctionFieldAlgebra stageSuppliedFunctionFieldAlgebra originalStageClosureTower
    stageSuppliedFunctionFieldClosure stageNativeFunctionFieldAlgebra
    stageNativeFunctionFieldClosure stageNativeAction B₀ g x
  apply (AX).injective
  let nativePoint : FirstCoverClosedPoint (U := (W).left) jE
      (SeparableClosure L) πC := B₀ x
  have leftReturn := (AX).apply_symm_apply
    (EX ((ψ g : ArithmeticFirstQuotient (π).toMonoidHom.ker) • x))
  have rightReturn : AX nativePoint = EX x := (AX).apply_symm_apply (EX x)
  have sourceAction := sourceClosureClosedPointEquiv_smul
    p hpoint eΩ E κ fE jE g nativePoint
  have coverAction := constantCoverClosedPointEquiv_smul k κ Ω c j E G rfl a ha (Q g) x
  let suppliedAction : MulAction (ArithmeticFirstQuotient (πΩ).toMonoidHom.ker)
      (FirstCoverClosedPoint (U := (W).left) jE Ω πΩ) :=
    firstCoverClosedPointAction (U := (W).left) jE Ω πΩ
  let suppliedFirst : ArithmeticFirstQuotient (πΩ).toMonoidHom.ker := Q g
  have returnAction := congrArg
    (suppliedAction.toSMul.smul suppliedFirst) rightReturn.symm
  exact leftReturn.trans (coverAction.trans (returnAction.trans sourceAction.symm))

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- The native closure coordinate keeps the original center on the
actual compactified constant cover. -/
theorem constantStageCanonicalClosedPointEquiv_base :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsIntegral (W).left :=
      isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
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
    let _ :
        Algebra (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosureAlgebra p (SeparableClosure L)
    let _ :
        IsSepClosure (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosure_isSepClosure p (SeparableClosure L)
    ∀ (x : FirstCoverClosedPoint j Ω π),
    firstCoverNormalizationBase jE (SeparableClosure L) πC (B x).val =
      firstCoverNormalizationBase jE Ω πΩ (EX x).val := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower stageIntegral
    stageSuppliedSepClosure stageSourceDominant stageSourcePreimmersion
    originalStageFunctionFieldAlgebra stageSuppliedFunctionFieldAlgebra originalStageClosureTower
    stageSuppliedFunctionFieldClosure stageNativeFunctionFieldAlgebra
    stageNativeFunctionFieldClosure x
  have h := sourceClosureClosedPointEquiv_base p hpoint eΩ E κ fE jE (B x)
  have hreturn : AX (B x) = EX x := (AX).apply_symm_apply (EX x)
  exact h.symm.trans (congrArg
    (fun suppliedPoint : FirstCoverClosedPoint (U := (W).left) jE Ω πΩ =>
      firstCoverNormalizationBase jE Ω πΩ suppliedPoint.val) hreturn)

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- The native stage center projects to the center of the same original
first-cover point on the original compactification. -/
theorem constantStageCanonicalClosedPointEquiv_original_base :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsIntegral (W).left :=
      isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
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
    let _ :
        Algebra (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosureAlgebra p (SeparableClosure L)
    let _ :
        IsSepClosure (W).left.functionField (SeparableClosure L) :=
      genericFieldSourceClosure_isSepClosure p (SeparableClosure L)
    ∀ (x : FirstCoverClosedPoint j Ω π),
    ((pullback c).obj (originalConstantFieldCover k E)).hom
        (firstCoverNormalizationBase jE (SeparableClosure L) πC (B x).val) =
      firstCoverNormalizationBase j Ω π (x).val := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower stageIntegral
    stageSuppliedSepClosure stageSourceDominant stageSourcePreimmersion
    originalStageFunctionFieldAlgebra stageSuppliedFunctionFieldAlgebra originalStageClosureTower
    stageSuppliedFunctionFieldClosure stageNativeFunctionFieldAlgebra
    stageNativeFunctionFieldClosure x
  rw [constantStageCanonicalClosedPointEquiv_base]
  change ((pullback c).obj (originalConstantFieldCover k E)).hom
    (firstCoverNormalizationBase jE Ω πΩ
      (constantCoverFirstNormalizationPointEquiv k κ Ω c j E G rfl a ha (x).val)) = _
  obtain ⟨z, hz⟩ := Quotient.exists_rep (x).val
  have hzMk : firstCoverNormalizationPointMk j Ω π z = x.val := hz
  let comparison := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G rfl a ha
  let cover := ((pullback c).obj (originalConstantFieldCover k E)).hom
  let project : FirstCoverNormalizationPoint (U := (W).left) jE Ω πΩ → C :=
    fun stageOrbit => cover (firstCoverNormalizationBase jE Ω πΩ stageOrbit)
  have hrepresentative := constantCoverFirstNormalizationPointEquiv_mk
    k κ Ω c j E G rfl a ha z
  have hstage := firstCoverNormalizationBase_mk (U := (W).left) jE Ω πΩ
    ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z)
  have horiginal := firstCoverNormalizationBase_mk j Ω π z
  have hbase := congrArg (fun f => f z)
    (constantCoverAbsoluteNormalizationIso_base k κ Ω c j E)
  have pointRepresentative := congrArg
    (fun originalOrbit : FirstCoverNormalizationPoint j Ω π =>
      project (comparison originalOrbit)) hzMk.symm
  have comparedRepresentative := congrArg project hrepresentative
  have stageCenter := congrArg (fun stageCenterPoint => cover stageCenterPoint) hstage
  have originalCenter := horiginal.symm.trans
    (congrArg (firstCoverNormalizationBase j Ω π) hzMk)
  exact pointRepresentative.trans (comparedRepresentative.trans
    (stageCenter.trans (hbase.trans originalCenter)))

/-- The actual center of an original first-cover point on the native
compactified constant stage. -/
def constantStageClosedPointOfOriginalFirst :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    FirstCoverClosedPoint j Ω π →
    closedPoints (constantBaseChangeCompactification k E c) := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower x
  let _ : IsIntegral (W).left :=
    isIntegral_left_of_isConnected_finiteEtale W
  let _ : IsSepClosure L Ω :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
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
  let _ :
      Algebra (W).left.functionField (SeparableClosure L) :=
    genericFieldSourceClosureAlgebra p (SeparableClosure L)
  let _ :
      IsSepClosure (W).left.functionField (SeparableClosure L) :=
    genericFieldSourceClosure_isSepClosure p (SeparableClosure L)
  exact
    firstCoverClosedPointBase jE (SeparableClosure L) πC (B x)

/-- Every closed stage center comes from an original first-cover point. -/
theorem constantStageClosedPointOfOriginalFirst_surjective :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    Function.Surjective (constantStageClosedPointOfOriginalFirst k κ Ω c j n) := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower
  let _ : IsIntegral (W).left :=
    isIntegral_left_of_isConnected_finiteEtale W
  let _ : IsSepClosure L Ω :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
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
  let _ :
      Algebra (W).left.functionField (SeparableClosure L) :=
    genericFieldSourceClosureAlgebra p (SeparableClosure L)
  let _ :
      IsSepClosure (W).left.functionField (SeparableClosure L) :=
    genericFieldSourceClosure_isSepClosure p (SeparableClosure L)
  exact
    (firstCoverClosedPointBase_surjective jE (SeparableClosure L) πC).comp (B).surjective

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- Every element of the actual covering first subgroup fixes the
center on that cover, as follows from the original descended point action. -/
theorem constantStageClosedPointOfOriginalFirst_smul_of_mem :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (g : ArithmeticFirstQuotient (π).toMonoidHom.ker),
    arithmeticFirstProjection π g ∈ G →
    ∀ (x : FirstCoverClosedPoint j Ω π),
    constantStageClosedPointOfOriginalFirst k κ Ω c j n (g • x) =
      constantStageClosedPointOfOriginalFirst k κ Ω c j n x := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower g hg x
  let _ : IsIntegral (W).left :=
    isIntegral_left_of_isConnected_finiteEtale W
  let _ : IsSepClosure L Ω :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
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
  let _ :
      Algebra (W).left.functionField (SeparableClosure L) :=
    genericFieldSourceClosureAlgebra p (SeparableClosure L)
  let _ :
      IsSepClosure (W).left.functionField (SeparableClosure L) :=
    genericFieldSourceClosure_isSepClosure p (SeparableClosure L)
  let _ : MulAction (ArithmeticFirstQuotient (πC).toMonoidHom.ker)
      (FirstCoverClosedPoint (U := (W).left) jE (SeparableClosure L) πC) :=
    firstCoverClosedPointAction (U := (W).left) jE (SeparableClosure L) πC
  let nativePoint : FirstCoverClosedPoint (U := (W).left) jE
      (SeparableClosure L) πC := B x
  let δ := (ψ).symm ⟨g, hg⟩
  have hδ : (ψ δ : ArithmeticFirstQuotient (π).toMonoidHom.ker) = g :=
    congrArg Subtype.val ((ψ).apply_symm_apply ⟨g, hg⟩)
  change firstCoverClosedPointBase jE (SeparableClosure L) πC (B (g • x)) =
    firstCoverClosedPointBase jE (SeparableClosure L) πC (B x)
  have coordinate :
      B ((ψ δ : ArithmeticFirstQuotient (π).toMonoidHom.ker) • x) =
        δ • nativePoint :=
    constantStageCanonicalClosedPointEquiv_smul k κ Ω c j n δ x
  have labelTransport := congrArg
    (fun firstElement : ArithmeticFirstQuotient (π).toMonoidHom.ker =>
      B (firstElement • x)) hδ
  have baseAction := firstCoverClosedPointBase_smul
    (U := (W).left) jE (SeparableClosure L) πC δ nativePoint
  exact (congrArg
    (firstCoverClosedPointBase (U := (W).left) jE (SeparableClosure L) πC)
    (labelTransport.symm.trans coordinate)).trans baseAction

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- On every actual constant stage, equal original arithmetic labels
give the same action on closed centers. The difference is geometric and
therefore lies in the actual covering first subgroup. -/
theorem constantStageClosedPointOfOriginalFirst_smul_eq_of_arithmetic_eq :
    let _ : Algebra k U.functionField :=
      (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (g h : ArithmeticFirstQuotient (π).toMonoidHom.ker),
    arithmeticFirstProjection π g = arithmeticFirstProjection π h →
    ∀ (x : FirstCoverClosedPoint j Ω π),
    constantStageClosedPointOfOriginalFirst k κ Ω c j n (g • x) =
      constantStageClosedPointOfOriginalFirst k κ Ω c j n (h • x) := by
  intro originalBaseAlgebra originalClosureBaseAlgebra originalClosureBaseTower g h hlabel x
  have hgeometric : arithmeticFirstProjection π (g * h⁻¹) = 1 := by
    rw [map_mul, map_inv, hlabel, mul_inv_cancel]
  have hmem : arithmeticFirstProjection π (g * h⁻¹) ∈ G := by
    rw [hgeometric]
    exact (G).one_mem
  have hcenter := constantStageClosedPointOfOriginalFirst_smul_of_mem
    k κ Ω c j n (g * h⁻¹) hmem (h • x)
  simpa only [mul_smul, inv_smul_smul] using hcenter

end AnabelianGeometry.FiniteField.ArithmeticSection
