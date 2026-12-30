/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageBoundary
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedCoordinates
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.GenericSourceRayTransport

/-!
# The actual constant-cover subgroup maps to its native ray quotient

The original arithmetic inverse-image subgroup is the native stage source
group through the proved actual point comparisons. The generic boundary ray
map then sends it to the original stage quotient. The finite-constant
comparison keeps every original absolute-abelian representative unchanged.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] GeometricallyIrreducible.geometricallyConnected
  constantStageBoundary_openGeometricallyIntegral

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]

variable [Algebra (RatFunc k) U.functionField]
  [let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField]
  (n : ℕ) [NeZero n]

local notation "K" => U.functionField
local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K Ω n))
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "p" => constantDegreeStageGenericSource k κ Ω (j ≫ c) n
local notation "s" => ξ L (SeparableClosure L) ≫ p
local notation "H" => OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup
  (arithmeticPreimageCover
  (arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω))
  (constantDegreeOpenNormal k κ n)))
local notation "T" => constantStageSourcePreimageEquiv k κ Ω (j ≫ c) n

local instance constantStageRaySource_constantsFiniteDimensional : FiniteDimensional k E :=
  (finiteConstantsInClosure k κ n).finiteDimensional

attribute [local instance] finite_finiteConstantsInClosure constantField_specMap_isFiniteEtale
  constantStageBoundary_smooth

local notation "hp" => constantStageGenericSource_base k κ Ω c j n
local notation "m" => reindexAlongPlaces L
  (openSourceBoundaryModulus c j : FunctionField.RayClass.Modulus k K)

local notation "B" => constantStageBoundaryRayEquiv k κ Ω c j n

/-- The original arithmetic subgroup maps to the actual geometric-system
ray quotient through its original generic source and boundary. -/
def constantStageRayPreimageHom :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k K L := IntermediateField.isScalarTower L
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let sourceModulus : FunctionField.RayClass.Modulus k K := openSourceBoundaryModulus c j
    let stageModulus : FunctionField.RayClass.Modulus k L :=
      reindexAlongPlaces L sourceModulus
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
      [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
      [HasPrincipalDivisors k L] [HasPrincipalDivisors E L],
    TopologicalAbelianization H →*
      (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup stageModulus) := by
  intro baseAlgebra closureAlgebra closureTower stageScalarTower stageFiniteDimensional
    sourceModulus stageModulus stageConstantAlgebra stageConstantTower
    stageSourceDominant stageSourcePreimmersion _ _ _ _ _ _ _ _
  exact
    (B).symm.toMonoidHom.comp
        ((genericBoundaryRayAbelianHom cE jE p hp).toMonoidHom.comp
          (TopologicalAbelianization.congr T).symm.toMonoidHom)

omit [IsLocallyNoetherian X] in
/-- The subgroup ray map is the actual native source ray map after the
same boundary comparison, on every original source abelian class. -/
theorem constantStageRayPreimageHom_source :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k K L := IntermediateField.isScalarTower L
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
      [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
      [HasPrincipalDivisors k L] [HasPrincipalDivisors E L],
    ∀ (a : TopologicalAbelianization π₁ᵉᵗ(s)),
    constantStageRayPreimageHom k κ Ω c j n (TopologicalAbelianization.congr T a) =
      (B).symm (genericBoundaryRayAbelianHom cE jE p hp a) := by
  intro baseAlgebra closureAlgebra closureTower stageScalarTower stageFiniteDimensional
    stageConstantAlgebra stageConstantTower
    stageSourceDominant stageSourcePreimmersion _ _ _ _ _ _ _ _ a
  change (B).symm (genericBoundaryRayAbelianHom cE jE p hp
    ((TopologicalAbelianization.congr T).symm (TopologicalAbelianization.congr T a))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

omit [IsLocallyNoetherian X] in
/-- Every original absolute-abelian representative goes to its literal
native stage quotient class. -/
theorem constantStageRayPreimageHom_absolute :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k K L := IntermediateField.isScalarTower L
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let sourceModulus : FunctionField.RayClass.Modulus k K := openSourceBoundaryModulus c j
    let stageModulus : FunctionField.RayClass.Modulus k L :=
      reindexAlongPlaces L sourceModulus
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
      [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
      [HasPrincipalDivisors k L] [HasPrincipalDivisors E L],
    ∀ (a : localAbsoluteAbelianProfinite L),
    constantStageRayPreimageHom k κ Ω c j n
        (TopologicalAbelianization.congr T
          (TopologicalAbelianization.map
            (fieldSourceAbsoluteGaloisHom L (SeparableClosure L) p) a)) =
      QuotientGroup.mk' (artinRaySubgroup stageModulus) a := by
  intro baseAlgebra closureAlgebra closureTower stageScalarTower stageFiniteDimensional
    sourceModulus stageModulus stageConstantAlgebra stageConstantTower
    stageSourceDominant stageSourcePreimmersion _ _ _ _ _ _ _ _ a
  have sourceCoordinate := constantStageRayPreimageHom_source k κ Ω c j n
    (TopologicalAbelianization.map
      (fieldSourceAbsoluteGaloisHom L (SeparableClosure L) p) a)
  have nativeCoordinate := genericBoundaryRayAbelianHom_fieldSource cE jE p hp a
  have boundaryCoordinate := constantStageBoundaryRayEquiv_mk k κ Ω c j n a
  exact sourceCoordinate.trans
    (((B).symm_apply_eq).mpr (nativeCoordinate.trans boundaryCoordinate.symm))

omit [IsLocallyNoetherian X] in
/-- The actual subgroup ray map is surjective, with original
absolute-abelian representatives providing its preimages. -/
theorem constantStageRayPreimageHom_surjective :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k K L := IntermediateField.isScalarTower L
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let sourceModulus : FunctionField.RayClass.Modulus k K := openSourceBoundaryModulus c j
    let stageModulus : FunctionField.RayClass.Modulus k L :=
      reindexAlongPlaces L sourceModulus
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
      [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
      [HasPrincipalDivisors k L] [HasPrincipalDivisors E L],
    Function.Surjective
      (β := localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup stageModulus)
      (constantStageRayPreimageHom k κ Ω c j n) := by
  intro baseAlgebra closureAlgebra closureTower stageScalarTower stageFiniteDimensional
    sourceModulus stageModulus stageConstantAlgebra stageConstantTower
      stageSourceDominant stageSourcePreimmersion _ _ _ _ _ _ _ _ g
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (artinRaySubgroup stageModulus) g
  exact ⟨TopologicalAbelianization.congr T
    (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom L (SeparableClosure L) p) a),
    constantStageRayPreimageHom_absolute k κ Ω c j n a⟩

end AnabelianGeometry.FiniteField.ArithmeticSection
