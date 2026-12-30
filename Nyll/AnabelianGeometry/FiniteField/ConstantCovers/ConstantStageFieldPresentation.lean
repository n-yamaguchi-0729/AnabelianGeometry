/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFieldRange
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation

/-!
# The actual function-field presentations of the selected constant stages

The selected generic source identifies every original full constant stage
with the function field of its actual smooth finite constant cover. Its
literal structural square uses the selected finite-constant algebra.
The generic-source separating-parameter theorem supplies the rational
presentation and its proofs together. The definitions here retain that
one choice for every subsequent native ray construction.

These choices are local instances only when explicitly enabled by a
consumer. They do not replace the original finite-constant algebra or
introduce reconstruction hypotheses.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField EtaleFundamentalGroups

namespace AnabelianGeometry.FiniteField.ArithmeticSection

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (f : U ⟶ Spec (.of k)) [GeometricallyConnected f] [GeometricallyIntegral f]
  [SmoothOfRelativeDimension 1 f]

variable (n : ℕ) [NeZero n]

local notation "E" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n)
local notation "L" =>
  FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k U.functionField Ω n)
local notation "W" => CategoryTheory.Functor.obj (pullback f) (originalConstantFieldCover k E)
local notation "fE" =>
  Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f
local notation "p" => constantDegreeStageGenericSource k κ Ω f n

/-- One separating rational presentation of the literal selected stage,
with its actual finite-constant coefficient map retained. -/
def constantStageFieldPresentation :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let _ : Algebra E L := constantDegreeStageConstantAlgebra k κ Ω f n
    let _ : IsScalarTower k E L := constantDegreeStageConstant_isScalarTower k κ Ω f n
    {a : Algebra (RatFunc E) L //
      let _ : Algebra (RatFunc E) L := a
      IsScalarTower E (RatFunc E) L ∧
        FiniteDimensional (RatFunc E) L ∧ Algebra.IsSeparable (RatFunc E) L} := by
  intro baseAlgebra closureAlgebra closureTower rationalAlgebra rationalTower functionField
    constantsAlgebra constantsTower
  have : FiniteDimensional k E := (finiteConstantsInClosure k κ n).finiteDimensional
  have : Finite E := finite_finiteConstantsInClosure k κ n
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  have : IsIntegral (W).left :=
    GeometricallyIntegral.geometrically_isIntegral
      (Spec.map (CommRingCat.ofHom (algebraMap k E)))
      (Limits.pullback.snd (originalConstantFieldCover k E).hom f)
      (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom f).flip
  have hbc : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  have hfESmooth : SmoothOfRelativeDimension 1 fE :=
    hbc.of_isPullback
      (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f).flip
      inferInstance
  have hpDominant : IsDominant p := constantDegreeStageGenericSource_isDominant k κ Ω f n
  have hpPreimmersion : IsPreimmersion p :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω f n
  exact @CurveModel.genericFieldSourceRatFuncAlgebra E L _ _ _ constantsAlgebra
    (W).left _ fE hfESmooth p hpDominant hpPreimmersion
    (constantDegreeStageGenericSource_base k κ Ω f n)

/-- The selected stage's rational algebra is the single presentation
constructed from its actual generic source. -/
@[instance_reducible]
def constantStageRatFuncAlgebra :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let _ : Algebra E L := constantDegreeStageConstantAlgebra k κ Ω f n
    let _ : IsScalarTower k E L := constantDegreeStageConstant_isScalarTower k κ Ω f n
    Algebra (RatFunc E) L := by
  intro baseAlgebra closureAlgebra closureTower rationalAlgebra rationalTower functionField
    constantsAlgebra constantsTower
  exact (constantStageFieldPresentation k κ Ω f n).val

/-- The rational presentation extends the original selected constant
algebra; its scalar square is supplied by the generic-source theorem. -/
theorem constantStageRatFuncTower :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let _ : Algebra E L := constantDegreeStageConstantAlgebra k κ Ω f n
    let _ : IsScalarTower k E L := constantDegreeStageConstant_isScalarTower k κ Ω f n
    let _ : Algebra (RatFunc E) L := constantStageRatFuncAlgebra k κ Ω f n
    IsScalarTower E (RatFunc E) L := by
  intro baseAlgebra closureAlgebra closureTower rationalAlgebra rationalTower functionField
    constantsAlgebra constantsTower stageRationalAlgebra
  exact (constantStageFieldPresentation k κ Ω f n).property.1

/-- Finite degree over the supplied rational field is proved from the
actual smooth selected cover. -/
theorem constantStageFunctionField :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let _ : Algebra E L := constantDegreeStageConstantAlgebra k κ Ω f n
    let _ : IsScalarTower k E L := constantDegreeStageConstant_isScalarTower k κ Ω f n
    let _ : Algebra (RatFunc E) L := constantStageRatFuncAlgebra k κ Ω f n
    FunctionField E L := by
  intro baseAlgebra closureAlgebra closureTower rationalAlgebra rationalTower functionField
    constantsAlgebra constantsTower stageRationalAlgebra
  exact (constantStageFieldPresentation k κ Ω f n).property.2.1

/-- Principal divisors belong to the same original stage and the same
selected finite constants, independently of the rational parameter. -/
theorem constantStagePrincipalDivisors :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let _ : Algebra E L := constantDegreeStageConstantAlgebra k κ Ω f n
    let _ : IsScalarTower k E L := constantDegreeStageConstant_isScalarTower k κ Ω f n
    HasPrincipalDivisors E L := by
  intro baseAlgebra closureAlgebra closureTower rationalAlgebra rationalTower functionField
    constantsAlgebra constantsTower
  have : FiniteDimensional k E := (finiteConstantsInClosure k κ n).finiteDimensional
  have : Finite E := finite_finiteConstantsInClosure k κ n
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  have : IsIntegral (W).left :=
    GeometricallyIntegral.geometrically_isIntegral
      (Spec.map (CommRingCat.ofHom (algebraMap k E)))
      (Limits.pullback.snd (originalConstantFieldCover k E).hom f)
      (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom f).flip
  have hbc : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  have hfESmooth : SmoothOfRelativeDimension 1 fE :=
    hbc.of_isPullback
      (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f).flip
      inferInstance
  have hpDominant : IsDominant p := constantDegreeStageGenericSource_isDominant k κ Ω f n
  have hpPreimmersion : IsPreimmersion p :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω f n
  exact @CurveModel.genericFieldSource_hasPrincipalDivisors E L _ _ _ constantsAlgebra
    (W).left _ fE hfESmooth p hpDominant hpPreimmersion
    (constantDegreeStageGenericSource_base k κ Ω f n)

end AnabelianGeometry.FiniteField.ArithmeticSection
