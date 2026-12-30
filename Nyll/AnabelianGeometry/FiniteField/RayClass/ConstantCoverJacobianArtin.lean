/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverJacobianCoordinates
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GeneralizedJacobianRayArtin

/-! # Transfer on the generalized Jacobians of nested constant covers -/

@[expose] public section

noncomputable section

universe u

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.Limits TopologicalSpace EtaleFundamentalGroups
open AlgebraicGeometry.SmoothProperCurve

namespace EtaleFundamentalGroups.Tame

open AnabelianGeometry.ArithmeticIsomorphisms
open AlgebraicGeometry.GeneralizedJacobian

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  GeometricallyIrreducible.geometricallyConnected

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))]
  (hEF : E ≤ F)
  {C X : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral X] [IsNormalIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]
  [GeometricallyConnected (j ≫ c)]

-- Match the projections in the native modulus before specializing Artin reciprocity.
local notation "ZE" =>
  Comma.left (MorphismProperty.Comma.toComma
    (@Functor.obj (FiniteEtale (Spec (CommRingCat.of k))) _ (FiniteEtale X) _
      (pullback (j ≫ c)) (originalConstantFieldCover k E) :
      MorphismProperty.Over (@IsFiniteEtale : MorphismProperty Scheme) ⊤ X))

local notation "ZF" =>
  Comma.left (MorphismProperty.Comma.toComma
    (@Functor.obj (FiniteEtale (Spec (CommRingCat.of k))) _ (FiniteEtale X) _
      (pullback (j ≫ c)) (originalConstantFieldCover k F) :
      MorphismProperty.Over (@IsFiniteEtale : MorphismProperty Scheme) ⊤ X))

attribute [local instance] finiteEtaleOverCategory artinSourceEIntegral artinSourceFIntegral

local notation "KE" => Scheme.functionField (ZE)

local notation "KF" => Scheme.functionField (ZF)

local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "cF" => constantBaseChangeCompactificationStructure k F c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "jF" => constantBaseChangeOpen k F c j
local notation "s" =>
  Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (IntermediateField.inclusion hEF)))
local notation "Y" => Limits.pullback cE s
local notation "cY" => pullback.snd cE s

attribute [local instance] smallConstantNativeModelGeometricallyIntegral
  nestedConstantNativeModelGeometricallyIntegral nestedConstantNativeModelIntegral
  CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

section JacobianArtin

open FunctionField.RayClass LocalClassFieldTheory
open scoped CategoryTheory.MonObj

variable [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsLocallyNoetherian X]
    (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
    [IsSepClosure X.functionField Ω] [IsSepClosed Ω]

local notation "mE" => Inertia.openSourceBoundaryModulus cE jE
local notation "mF" => Inertia.openSourceBoundaryModulus cF jF

/-- The function field coordinate of a curve model is essentially of finite type. -/
theorem curveModelEssFiniteType
    {L K : Type u} [Field L] [Field K] [Algebra L K] (M : CurveModel L K) :
    Algebra.EssFiniteType L K := by
  let : Algebra L M.C.functionField := M.functionFieldAlgebra
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  exact (Algebra.EssFiniteType.iff_of_algEquiv M.ffAlgEquiv.symm).mp
    (essFiniteType_functionField M.toBase)

/-- Conorm of a degree-zero divisor transfers the Artin value of its Jacobian point. -/
theorem constantCoverJacobianPointArtin_transfer_of_conorm :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let tower := constantCoverSourceTower k κ E F hEF c j
    let _ : Algebra E F := tower.constants
    let _ : Algebra E KE :=
      (@baseToFunctionField E _ (ZE) (artinSourceEIntegral k κ E c j) (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF :=
      (@baseToFunctionField F _ (ZF) (artinSourceFIntegral k κ F c j) (jF ≫ cF)).toAlgebra
    let _ : Algebra F (Y : Scheme.{u}).functionField := (baseToFunctionField (cY)).toAlgebra
    let M := boundaryCurveModel cE jE
    let eF := constantCoverCompactificationFieldCoordinate k κ E F hEF c j
    let N := (CurveModel.ofSmoothProperCurve (cY)).reparametrizeField eF
    let _ : GeometricallyIntegral M.toBase :=
      smallConstantNativeModelGeometricallyIntegral k κ E c
    let _ : GeometricallyIntegral N.toBase :=
      nestedConstantNativeModelGeometricallyIntegral k κ E F hEF c
    let _ : IsCurveOver E KE :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one M.toBase
        M.ffEquiv M.ffEquiv_algebraMap
    let _ : IsCurveOver F KF :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one N.toBase
        N.ffEquiv N.ffEquiv_algebraMap
    let _ : Algebra.EssFiniteType E KE := curveModelEssFiniteType M
    let _ : Algebra.EssFiniteType F KF := curveModelEssFiniteType N
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE] [FunctionField E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF] [FunctionField F KF]
      {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of E))))
      (hD : M.functionFieldModulus D = mE),
    let DL := D.changeBaseOfIdentity s
    let hDL := constantCoverCartierBoundary_scalarExtension k κ E F hEF c j D hD
    let iE := M.jacobianPointRayArtinEquiv D mE hD M.constantsAreBase_of_geometricallyIntegral
    let iF := N.jacobianPointRayArtinEquiv DL mF hDL N.constantsAreBase_of_geometricallyIntegral
    ∀ (A : (M.functionFieldModulus D).divAwayZero)
      (B : (N.functionFieldModulus DL).divAwayZero),
    B.val = constantCoverDivisorConorm k κ E F hEF c j A.val →
    constantCoverRayTransfer k κ E c j Ω F hEF
      (iE (M.divisorClassPoint D ((M.functionFieldModulus D).mkZero A))).val =
      (iF (N.divisorClassPoint DL ((N.functionFieldModulus DL).mkZero B))).val := by
  intro finiteE finiteF tower constants coeffE coeffF base M eF N geomM geomN
    curveE curveF essE essF ratE towerE funE ratF towerF funF d D hD DL hDL iE iF A B hB
  have hCE := M.constantsAreBase_of_geometricallyIntegral
  have hCF := N.constantsAreBase_of_geometricallyIntegral
  let modulusE : FunctionField.RayClass.Modulus E KE := mE
  let modulusF : FunctionField.RayClass.Modulus F KF := mF
  let tr : (localAbsoluteAbelianProfinite KE ⧸ artinRaySubgroup modulusE) →
      (localAbsoluteAbelianProfinite KF ⧸ artinRaySubgroup modulusF) :=
    fun x => constantCoverRayTransfer k κ E c j Ω F hEF x
  let conorm : Divisor E KE → Divisor F KF := constantCoverDivisorConorm k κ E F hEF c j
  have htr (A₀ : modulusE.divAway) (B₀ : modulusF.divAway) (h₀ : B₀.val = conorm A₀.val) :
      tr (Additive.toMul (divisorAwayArtin modulusE A₀)) =
        Additive.toMul (divisorAwayArtin modulusF B₀) := by
    have h := constantCoverRayTransfer_divisorAway_of_conorm k κ E F hEF c j Ω A₀ B₀ h₀
    dsimp only at h
    unfold tr modulusE modulusF finiteE finiteF
    with_reducible_and_instances exact h
  exact M.jacobianPointRayArtinEquiv_transfer_of_conorm D modulusE hD N DL modulusF hDL
    hCE hCF tr conorm htr A B hB

/-- The transfer square for the Artin class of a degree-zero divisor point. -/
theorem constantCoverJacobianPointArtin_transfer_mkZero :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let tower := constantCoverSourceTower k κ E F hEF c j
    let _ : Algebra E F := tower.constants
    let _ : Algebra E KE :=
      (@baseToFunctionField E _ (ZE) (artinSourceEIntegral k κ E c j) (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF :=
      (@baseToFunctionField F _ (ZF) (artinSourceFIntegral k κ F c j) (jF ≫ cF)).toAlgebra
    let _ : Algebra F (Y : Scheme.{u}).functionField := (baseToFunctionField (cY)).toAlgebra
    let M := boundaryCurveModel cE jE
    let eF := constantCoverCompactificationFieldCoordinate k κ E F hEF c j
    let N := (CurveModel.ofSmoothProperCurve (cY)).reparametrizeField eF
    let _ : GeometricallyIntegral M.toBase :=
      smallConstantNativeModelGeometricallyIntegral k κ E c
    let _ : GeometricallyIntegral N.toBase :=
      nestedConstantNativeModelGeometricallyIntegral k κ E F hEF c
    let _ : IsCurveOver E KE :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one M.toBase
        M.ffEquiv M.ffEquiv_algebraMap
    let _ : IsCurveOver F KF :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one N.toBase
        N.ffEquiv N.ffEquiv_algebraMap
    let _ : Algebra.EssFiniteType E KE := curveModelEssFiniteType M
    let _ : Algebra.EssFiniteType F KF := curveModelEssFiniteType N
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE] [FunctionField E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF] [FunctionField F KF]
      {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of E))))
      (hD : M.functionFieldModulus D = mE),
    let DL := D.changeBaseOfIdentity s
    let hDL := constantCoverCartierBoundary_scalarExtension k κ E F hEF c j D hD
    let T := Over.mk (𝟙 (Spec (.of F)))
    let a : (Over.map s).obj T ⟶ Over.mk (𝟙 (Spec (.of E))) :=
      Over.homMk s ((Category.comp_id _).trans (Category.id_comp _).symm)
    let iE := M.jacobianPointRayArtinEquiv D mE hD M.constantsAreBase_of_geometricallyIntegral
    let iF := N.jacobianPointRayArtinEquiv DL mF hDL N.constantsAreBase_of_geometricallyIntegral
    ∀ A : (M.functionFieldModulus D).divAwayZero,
    let P := M.divisorClassPoint D ((M.functionFieldModulus D).mkZero A)
    let PL := (groupScalarExtensionPointEquiv M.toBase D F T).symm (a ≫ P)
    constantCoverRayTransfer k κ E c j Ω F hEF (iE P).val = (iF PL).val := by
  intro finiteE finiteF tower constants coeffE coeffF base M eF N geomM geomN
    curveE curveF essE essF ratE towerE funE ratF towerF funF d D hD DL hDL T a iE iF A P PL
  obtain ⟨B, hB, hscalar⟩ :=
    constantCoverCartierPoint_scalarExtension_onDivisor k κ E F hEF c j D A
  let Q := N.divisorClassPoint DL ((N.functionFieldModulus DL).mkZero B)
  have hQ : Q = PL := by
    apply (groupScalarExtensionPointEquiv M.toBase D F T).injective
    exact hscalar.trans
      ((groupScalarExtensionPointEquiv M.toBase D F T).apply_symm_apply _).symm
  have h := constantCoverJacobianPointArtin_transfer_of_conorm k κ E F hEF c j Ω D hD A B hB
  exact h.trans (congrArg (fun Z => (iF Z).val) hQ)

/-- Scalar extension on all rational points of the boundary Jacobian
intertwines the original transfer in the ray coordinates of the two covers. -/
theorem constantCoverJacobianPointArtin_transfer :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let tower := constantCoverSourceTower k κ E F hEF c j
    let _ : Algebra E F := tower.constants
    let _ : Algebra E KE :=
      (@baseToFunctionField E _ (ZE) (artinSourceEIntegral k κ E c j) (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF :=
      (@baseToFunctionField F _ (ZF) (artinSourceFIntegral k κ F c j) (jF ≫ cF)).toAlgebra
    let _ : Algebra F (Y : Scheme.{u}).functionField := (baseToFunctionField (cY)).toAlgebra
    let M := boundaryCurveModel cE jE
    let eF := constantCoverCompactificationFieldCoordinate k κ E F hEF c j
    let N := (CurveModel.ofSmoothProperCurve (cY)).reparametrizeField eF
    let _ : GeometricallyIntegral M.toBase :=
      smallConstantNativeModelGeometricallyIntegral k κ E c
    let _ : GeometricallyIntegral N.toBase :=
      nestedConstantNativeModelGeometricallyIntegral k κ E F hEF c
    let _ : IsCurveOver E KE :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one M.toBase
        M.ffEquiv M.ffEquiv_algebraMap
    let _ : IsCurveOver F KF :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one N.toBase
        N.ffEquiv N.ffEquiv_algebraMap
    let _ : Algebra.EssFiniteType E KE := curveModelEssFiniteType M
    let _ : Algebra.EssFiniteType F KF := curveModelEssFiniteType N
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE] [FunctionField E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF] [FunctionField F KF]
      {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of E))))
      (hD : M.functionFieldModulus D = mE),
    let DL := D.changeBaseOfIdentity s
    let hDL := constantCoverCartierBoundary_scalarExtension k κ E F hEF c j D hD
    let T := Over.mk (𝟙 (Spec (.of F)))
    let a : (Over.map s).obj T ⟶ Over.mk (𝟙 (Spec (.of E))) :=
      Over.homMk s ((Category.comp_id _).trans (Category.id_comp _).symm)
    let iE := M.jacobianPointRayArtinEquiv D mE hD M.constantsAreBase_of_geometricallyIntegral
    let iF := N.jacobianPointRayArtinEquiv DL mF hDL N.constantsAreBase_of_geometricallyIntegral
    ∀ P : Over.mk (𝟙 (Spec (.of E))) ⟶ (groupScheme M.toBase D).X,
    let PL := (groupScalarExtensionPointEquiv M.toBase D F T).symm (a ≫ P)
    constantCoverRayTransfer k κ E c j Ω F hEF (iE P).val = (iF PL).val := by
  intro finiteE finiteF tower constants coeffE coeffF base M eF N geomM geomN
    curveE curveF essE essF ratE towerE funE ratF towerF funF d D hD DL hDL T a iE iF P PL
  have hCE := M.constantsAreBase_of_geometricallyIntegral
  obtain ⟨A, hA⟩ := M.divisorClassPoint_mkZero_surjective D hCE P
  subst P
  exact constantCoverJacobianPointArtin_transfer_mkZero k κ E F hEF c j Ω D hD A

/-- The Artin square on the tame abelianizations of the original covers. -/
theorem constantCoverJacobianPointTameArtin_transfer :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let tower := constantCoverSourceTower k κ E F hEF c j
    let _ : Algebra E F := tower.constants
    let _ : Algebra E KE :=
      (@baseToFunctionField E _ (ZE) (artinSourceEIntegral k κ E c j) (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF :=
      (@baseToFunctionField F _ (ZF) (artinSourceFIntegral k κ F c j) (jF ≫ cF)).toAlgebra
    let _ : Algebra F (Y : Scheme.{u}).functionField := (baseToFunctionField (cY)).toAlgebra
    let M := boundaryCurveModel cE jE
    let eF := constantCoverCompactificationFieldCoordinate k κ E F hEF c j
    let N := (CurveModel.ofSmoothProperCurve (cY)).reparametrizeField eF
    let _ : GeometricallyIntegral M.toBase :=
      smallConstantNativeModelGeometricallyIntegral k κ E c
    let _ : GeometricallyIntegral N.toBase :=
      nestedConstantNativeModelGeometricallyIntegral k κ E F hEF c
    let _ : IsCurveOver E KE :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one M.toBase
        M.ffEquiv M.ffEquiv_algebraMap
    let _ : IsCurveOver F KF :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one N.toBase
        N.ffEquiv N.ffEquiv_algebraMap
    let _ : Algebra.EssFiniteType E KE := curveModelEssFiniteType M
    let _ : Algebra.EssFiniteType F KF := curveModelEssFiniteType N
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE] [FunctionField E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF] [FunctionField F KF]
      {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of E))))
      (hD : M.functionFieldModulus D = mE),
    let DL := D.changeBaseOfIdentity s
    let hDL := constantCoverCartierBoundary_scalarExtension k κ E F hEF c j D hD
    let T := Over.mk (𝟙 (Spec (.of F)))
    let a : (Over.map s).obj T ⟶ Over.mk (𝟙 (Spec (.of E))) :=
      Over.homMk s ((Category.comp_id _).trans (Category.id_comp _).symm)
    let iE := M.jacobianPointRayArtinEquiv D mE hD M.constantsAreBase_of_geometricallyIntegral
    let iF := N.jacobianPointRayArtinEquiv DL mF hDL N.constantsAreBase_of_geometricallyIntegral
    ∀ P : Over.mk (𝟙 (Spec (.of E))) ⟶ (groupScheme M.toBase D).X,
    let PL := (groupScalarExtensionPointEquiv M.toBase D F T).symm (a ≫ P)
    let eE := constantCoverRayTameAbelianEquiv k κ E c j Ω
    let eL := constantCoverRayTameAbelianEquiv k κ F c j Ω
    constantCoverTameTransfer k κ E c j Ω F hEF (eE (iE P).val) = eL (iF PL).val := by
  intro finiteE finiteF tower constants coeffE coeffF base M eF N geomM geomN
    curveE curveF essE essF ratE towerE funE ratF towerF funF d D hD DL hDL T a iE iF P PL eE eL
  have h := constantCoverJacobianPointArtin_transfer k κ E F hEF c j Ω D hD P
  have h' := congrArg (fun x => eL x) h
  change eL (eL.symm (constantCoverTameTransfer k κ E c j Ω F hEF (eE (iE P).val))) =
    eL (iF PL).val at h'
  exact (eL.apply_symm_apply _).symm.trans h'

end JacobianArtin

end EtaleFundamentalGroups.Tame
