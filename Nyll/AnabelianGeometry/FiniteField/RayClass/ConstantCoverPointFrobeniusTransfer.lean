/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverArtinTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricAbel

/-! # Frobenius transfer for the original open-curve points -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open FunctionField.RayClass LocalClassFieldTheory
open AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

universe u

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsAlgClosed κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsFiniteEtale (Spec.algebraMap k E)]
  {C X : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C] [IsIntegral X] [IsNormalIntegral X]
  [IsLocallyNoetherian X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] [GeometricallyConnected c]
  (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u})]

local notation "q" => coefficientModelMap (Spec.algebraMap k κ) c j ≫
  Limits.pullback.fst (Spec.algebraMap k κ) c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "KE" => (Scheme.functionField ZE)
local notation "T[" K "]" => Over.mk (Spec.algebraMap k K)
local notation "O" => Over.mk (j ≫ c)

omit [IsAlgClosed κ] [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsLocallyNoetherian X] in
private theorem constantCoverOriginalPoint_place_restrict
    (P : T[E] ⟶ O) :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let v := Inertia.rationalPointEquivDegreeOneInteriorPlace cE jE
      (constantCoverRationalPointOfOriginal c j P)
    constantCoverGeometricPlaceRestrict k κ E c j
      (originalGeometricRationalPointPlace (j ≫ c) q (originalGeometricOpen_structure k κ c j)
        (intermediateFieldPointMap E ≫ P)) = v.val := by
  intro coefficient v
  let p := constantCoverRationalPointOfOriginal c j P
  let a := intermediateFieldPointMap E
  have hP : Spec.algebraMap E κ ≫ p.val ≫
      pullback.snd (Spec.algebraMap k E) (j ≫ c) = (a ≫ P).left :=
    congrArg (Spec.algebraMap E κ ≫ ·) (constantCoverRationalPointOfOriginal_comp c j P)
  let v' : {v : Place E KE // v.IsRational} :=
    ⟨v.val, (v.val.isRational_iff_deg_eq_one).mpr v.property.2⟩
  have hLift := constantCoverRationalGeometricPlaceLift_point k κ E c j p (a ≫ P) hP
  exact (congrArg (constantCoverGeometricPlaceRestrict k κ E c j) hLift.symm).trans
    (constantCoverRationalGeometricPlaceLift_restrict k κ E c j v')

variable (F : IntermediateField k κ) [FiniteDimensional k F]
  [IsAlgClosure F κ] [IsSepClosure F κ] [IsFiniteEtale (Spec.algebraMap k F)] (hEF : E ≤ F)

local notation "jF" => constantBaseChangeOpen k F c j
local notation "cF" => constantBaseChangeCompactificationStructure k F c
local notation "ZF" => constantBaseChangeCompactification k F (j ≫ c)
local notation "KF" => (Scheme.functionField ZF)
local notation "r" => constantIntermediatePullbackMap k κ E F hEF (j ≫ c)
local notation "mE" => Inertia.openSourceBoundaryModulus cE jE
local notation "mF" => Inertia.openSourceBoundaryModulus cF jF

omit [IsAlgClosed κ] [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsLocallyNoetherian X] in
private theorem constantCoverOriginalPoint_tower_place
    (P : T[E] ⟶ O) :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    have _ : CategoryTheory.PreGaloisCategory.IsConnected (FiniteEtale.mk r) := by
      let W := FiniteEtale.mk r
      let : ConnectedSpace W.left := nestedConstantCover_connected k κ (j ≫ c) F
      exact isConnected_of_connectedSpace_left W
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE KF := constantCoverSource_coefficientTower k κ E F hEF c j
    have _ : FiniteDimensional KE KF :=
      finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
    have _ : Algebra.IsIntegral KE KF := Algebra.IsIntegral.of_finite KE KF
    let v := Inertia.rationalPointEquivDegreeOneInteriorPlace cE jE
      (constantCoverRationalPointOfOriginal c j P)
    let w := Inertia.rationalPointEquivDegreeOneInteriorPlace cF jF
      (constantCoverRationalPointOfOriginal c j (intermediateFieldPointInclusion hEF ≫ P))
    (w.val.forgetConstants (K := E)).restrict KE = v.val := by
  intro coefficientE coefficientF connected constants ground field
    coefficientTower fieldTower finite integral v w
  let p := intermediateFieldPointMap E ≫ P
  let W := originalGeometricRationalPointPlace (j ≫ c) q
    (originalGeometricOpen_structure k κ c j) p
  have hE : constantCoverGeometricPlaceRestrict k κ E c j W = v.val :=
    constantCoverOriginalPoint_place_restrict k κ E c j P
  have hmap : intermediateFieldPointMap F ≫ (intermediateFieldPointInclusion hEF ≫ P) = p :=
    intermediateFieldPointMap_comp_inclusion_assoc hEF P
  have hF : constantCoverGeometricPlaceRestrict k κ F c j W = w.val := by
    have h := constantCoverOriginalPoint_place_restrict k κ F c j
      (intermediateFieldPointInclusion hEF ≫ P)
    rw [hmap] at h
    exact h
  apply Place.ext
  rw [Place.restrict_toValuationSubring, Place.forgetConstants_toValuationSubring, ← hE, ← hF]
  exact constantCoverGeometricPlaceRestrict_inclusion k κ E c j F hEF W

omit [IsAlgClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ] in
/-- The actual scalar extension of an original point has Frobenius equal
to transfer of its original Frobenius in the native ray groups. -/
theorem constantCoverRayTransfer_originalPointFrobenius
    (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
    [IsSepClosure X.functionField Ω] [IsSepClosed Ω] (P : T[E] ⟶ O) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    constantCoverRayTransfer k κ E c j Ω F hEF
      (rationalPointRayFrobenius cE jE (constantCoverRationalPointOfOriginal c j P)) =
        rationalPointRayFrobenius cF jF
          (constantCoverRationalPointOfOriginal c j (intermediateFieldPointInclusion hEF ≫ P)) := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF
  let v := Inertia.rationalPointEquivDegreeOneInteriorPlace cE jE
    (constantCoverRationalPointOfOriginal c j P)
  let w := Inertia.rationalPointEquivDegreeOneInteriorPlace cF jF
    (constantCoverRationalPointOfOriginal c j (intermediateFieldPointInclusion hEF ≫ P))
  let R := FiniteEtale.mk r
  have : CategoryTheory.PreGaloisCategory.IsConnected R := by
    let : ConnectedSpace R.left := nestedConstantCover_connected k κ (j ≫ c) F
    exact isConnected_of_connectedSpace_left R
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  let : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
  let : Algebra KE KF := finiteEtaleFunctionFieldAlgebra R
  have : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E KE KF := constantCoverSource_coefficientTower k κ E F hEF c j
  have : FiniteDimensional KE KF := finiteDimensional_functionField_of_finiteEtale_isConnected R
  have : Algebra.IsIntegral KE KF := Algebra.IsIntegral.of_finite KE KF
  have hr : (w.val.forgetConstants (K := E)).restrict KE = v.val :=
    constantCoverOriginalPoint_tower_place k κ E c j F hEF P
  have hRat : ((w.val.forgetConstants (K := E)).restrict KE).IsRational :=
    hr.symm ▸ (v.val.isRational_iff_deg_eq_one.mpr v.property.2)
  let T := constantCoverRayTransfer k κ E c j Ω F hEF
  have ht := constantCoverRayTransfer_arithmeticFrobenius k κ E F hEF c j Ω w.val w.property.1 hRat
  change T (arithmeticRayFrobenius mE v.val v.property.1) =
    arithmeticRayFrobenius mF w.val w.property.1
  let a := (w.val.forgetConstants (K := E)).restrict KE
  have ha : mE a = 0 := (congrArg (fun z : Place E KE => mE z) hr).trans v.property.1
  have htransfer : T (arithmeticRayFrobenius mE a ha) =
      arithmeticRayFrobenius mF w.val w.property.1 := ht
  have congrPlace (x y : Place E KE) (hx : mE x = 0) (hy : mE y = 0)
      (hxy : x = y) : arithmeticRayFrobenius mE x hx = arithmeticRayFrobenius mE y hy := by
    subst y
    rfl
  exact (congrArg T (congrPlace a v.val ha v.property.1 hr)).symm.trans htransfer

end EtaleFundamentalGroups.Tame
