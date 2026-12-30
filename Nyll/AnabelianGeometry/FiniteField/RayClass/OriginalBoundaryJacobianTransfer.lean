/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverJacobianNativeTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.JacobianPointTowerGluing
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryJacobian

/-! # Coefficient restriction for the original boundary Jacobians -/

public section

noncomputable section

universe u

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.Limits NeronModelInfra
open FunctionField.RayClass

namespace EtaleFundamentalGroups.Tame

open AlgebraicGeometry.GeneralizedJacobian AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms

open scoped CategoryTheory.MonObj

attribute [local instance] originalJacobianNativeSmooth originalJacobianNativeGeometricallyIntegral
  GeometricallyIrreducible.geometricallyConnected filteredCommGrpHasColimitsOfShape

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  (E F : IntermediateField k κ)
  [IsFiniteEtale (Spec.algebraMap k E)] [IsFiniteEtale (Spec.algebraMap k F)] (hEF : E ≤ F)
  {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c]
  {d dE dF : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (DE : RelEffCartierDiv (constantBaseChangeCompactificationStructure k E c)
    dE (𝟙 (Spec (.of E))))
  (DF : RelEffCartierDiv (constantBaseChangeCompactificationStructure k F c)
    dF (𝟙 (Spec (.of F))))

local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "cF" => constantBaseChangeCompactificationStructure k F c
local notation "sE" => Spec.algebraMap k E
local notation "sF" => Spec.algebraMap k F
local notation "sEF" =>
  Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (IntermediateField.inclusion hEF)))
local notation "LE" => D.changeBaseOfIdentity sE
local notation "LF" => D.changeBaseOfIdentity sF
local notation "LEF" => DE.changeBaseOfIdentity sEF
local notation "eE" => pullbackSymmetry sE c
local notation "eF" => pullbackSymmetry sF c
local notation "hPB" => constantIntermediatePullbackMap_isPullback k κ E F hEF c
local notation "eEF" => IsPullback.isoPullback (hPB)
local notation "TE" => Over.mk (𝟙 (Spec (CommRingCat.of E)))
local notation "TF" => Over.mk (𝟙 (Spec (CommRingCat.of F)))

/-- Extending a native Cartier representative and then passing to the
original Jacobian is restriction of its original point along the inclusion. -/
theorem constantCoverOriginalJacobianPointEquiv_extendRaw
    (bE : DE.I.subscheme ≅ (LE).I.subscheme)
    (bF : DF.I.subscheme ≅ (LF).I.subscheme)
    (bEF : DF.I.subscheme ≅ (LEF).I.subscheme)
    (wE : modulusCurveMap DE ≫ (eE).hom = bE.hom ≫ modulusCurveMap LE)
    (wF : modulusCurveMap DF ≫ (eF).hom = bF.hom ≫ modulusCurveMap LF)
    (wEF : modulusCurveMap DF ≫ (eEF).hom = bEF.hom ≫ modulusCurveMap LEF)
    (z : modulusPicardZeroSubgroup cE (modulusCurveMap DE) TE) :
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let heEF := (hPB).isoPullback_hom_snd
    let zF := extendedCoefficientZeroClass cE cF DE DF eEF heEF bEF wEF z
    constantCoverOriginalJacobianPointEquiv c D DF bF wF (pointOfRawClass cF DF zF) =
      intermediateFieldPointInclusion hEF ≫
        constantCoverOriginalJacobianPointEquiv c D DE bE wE (pointOfRawClass cE DE z) := by
  intro algebraEF heEF zF
  let heE := pullbackSymmetry_hom_comp_snd sE c
  let heF := pullbackSymmetry_hom_comp_snd sF c
  let a := intermediateFieldPointInclusion hEF
  have hE : (eE).hom ≫ pullback.fst c sE = pullback.snd sE c :=
    pullbackSymmetry_hom_comp_fst sE c
  have hF : (eF).hom ≫ pullback.fst c sF = pullback.snd sF c :=
    pullbackSymmetry_hom_comp_fst sF c
  have hEF₁ : (eEF).hom ≫ pullback.fst cE sEF = constantIntermediatePullbackMap k κ E F hEF c :=
    (hPB).isoPullback_hom_fst
  have hEF₂ : constantIntermediatePullbackMap k κ E F hEF c ≫ pullback.snd sE c =
      pullback.snd sF c := constantIntermediatePullbackMap_snd k κ E F hEF c
  have hp : (eEF).hom ≫ pullback.fst cE sEF ≫ (eE).hom ≫ pullback.fst c sE =
      (eF).hom ≫ pullback.fst c sF :=
    (congrArg (fun q => (eEF).hom ≫ pullback.fst cE sEF ≫ q) hE).trans
      ((Category.assoc (eEF).hom (pullback.fst cE sEF) (pullback.snd sE c)).symm.trans
        ((congrArg (· ≫ pullback.snd sE c) hEF₁).trans (hEF₂.trans hF.symm)))
  have h := originalCoefficientZeroClass_tower c cE cF D DE DF eE eF eEF heE heF heEF
    bE bF bEF wE wF wEF a rfl hp z
  let zE' := originalCoefficientZeroClass c cE D DE eE heE bE wE z
  exact (constantCoverOriginalJacobianPointEquiv_pointOfRawClass c D DF bF wF zF).trans
    ((congrArg (pointOfRawClass c D) h).trans
      ((pointOfRawClass_comp c D a zE').symm.trans
        (congrArg (a ≫ ·)
          (constantCoverOriginalJacobianPointEquiv_pointOfRawClass c D DE bE wE z).symm)))


section ArithmeticTransfer

variable [Finite k] [FiniteDimensional k E] [FiniteDimensional k F]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  [IsIntegral X] [IsNormalIntegral X] {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U]
  [IsLocallyNoetherian U] (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "jE" => constantBaseChangeOpen k E c j
local notation "jF" => constantBaseChangeOpen k F c j
local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "ZF" => constantBaseChangeCompactification k F (j ≫ c)
local notation "KE" => Scheme.functionField ZE
local notation "KF" => Scheme.functionField ZF
local notation "mE" => Inertia.openSourceBoundaryModulus cE jE
local notation "mF" => Inertia.openSourceBoundaryModulus cF jF

/-- The native arithmetic transfer agrees on original Jacobian points with
precomposition by the inclusion of the two coefficient fields. -/
theorem constantCoverJacobianPointTransfer_original :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF]
      (hDE : (boundaryCurveModel cE jE).functionFieldModulus DE = mE)
      (hDF : (boundaryCurveModel cF jF).functionFieldModulus DF = mF)
      (bE : DE.I.subscheme ≅ (LE).I.subscheme) (bF : DF.I.subscheme ≅ (LF).I.subscheme)
      (wE : modulusCurveMap DE ≫ (eE).hom = bE.hom ≫ modulusCurveMap LE)
      (wF : modulusCurveMap DF ≫ (eF).hom = bF.hom ≫ modulusCurveMap LF)
      (P : TE ⟶ (groupScheme cE DE).X),
    constantCoverOriginalJacobianPointEquiv c D DF bF wF
        (constantCoverJacobianPointTransfer k κ E F hEF c j Ω DE DF hDE hDF P) =
      intermediateFieldPointInclusion hEF ≫
        constantCoverOriginalJacobianPointEquiv c D DE bE wE P := by
  intro finiteE finiteF baseE baseF ratE towerE ffE principalE ratF towerF ffF principalF
    hDE hDF bE bF wE wF P
  let M := boundaryCurveModel cE jE
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  have : IsCurveOver E KE :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one M.toBase
      M.ffEquiv M.ffEquiv_algebraMap
  have : Algebra.EssFiniteType E KE := curveModelEssFiniteType M
  have : GeometricallyIntegral M.toBase := inferInstanceAs (GeometricallyIntegral cE)
  have hConst := M.constantsAreBase_of_geometricallyIntegral
  obtain ⟨A, hA⟩ := M.divisorClassPoint_mkZero_surjective DE hConst P
  let z := Additive.toMul (M.divisorClassPicardZeroEquiv DE ((M.functionFieldModulus DE).mkZero A))
  have hP : pointOfRawClass cE DE z = P := hA
  obtain ⟨bEF, wEF, ht⟩ := constantCoverJacobianPointTransfer_eq_scalarExtension
    k κ E F hEF c j Ω DE DF hDE hDF
  let cY := pullback.snd cE sEF
  let heEF := (hPB).isoPullback_hom_snd
  let zF := extendedCoefficientZeroClass cE cF DE DF eEF heEF bEF wEF z
  let a := coefficientTestToIdentity (K := E) (L := F)
  let p := (groupScalarExtensionPointEquiv cE DE F TF).symm
  let g := (groupSchemeCurveIso cY cF LEF DF eEF heEF bEF wEF).hom.hom.hom.hom
  have hpoint : p (a ≫ P) ≫ g = pointOfRawClass cF DF zF :=
    (congrArg (fun Q => p (a ≫ Q) ≫ g) hP.symm).trans
      (extendedCoefficientZeroClass_point cE cF DE DF eEF heEF bEF wEF z)
  let pF := constantCoverOriginalJacobianPointEquiv c D DF bF wF
  let pE := constantCoverOriginalJacobianPointEquiv c D DE bE wE
  let f := intermediateFieldPointInclusion hEF
  exact (congrArg pF ((ht P).trans hpoint)).trans
    ((constantCoverOriginalJacobianPointEquiv_extendRaw
      k κ E F hEF c D DE DF bE bF bEF wE wF wEF z).trans
      (congrArg (fun Q => f ≫ pE Q) hP))

end ArithmeticTransfer

end EtaleFundamentalGroups.Tame
