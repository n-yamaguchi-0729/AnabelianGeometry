/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverJacobianCoordinates
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalRayNorm
public import Nyll.JacobianVarieties.Generalized.DivisorClassPointCurveIso
public import Nyll.JacobianVarieties.Generalized.CoefficientClassTower

/-! # The original boundary Jacobian on finite constant covers -/

public section

noncomputable section

universe u

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.Limits TopologicalSpace NeronModelInfra Opposite
open AlgebraicGeometry.GeneralizedJacobian AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms
open FunctionField.RayClass

namespace EtaleFundamentalGroups.Tame

section OriginalBoundary

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  GeometricallyIrreducible.geometricallyConnected
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {C X : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C] [IsIntegral X] [IsNormalIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]

local notation "s" => Spec.algebraMap k E
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "KE" => Scheme.functionField (ZE)
local notation "KU" => Scheme.functionField X

/-- The full Cartier ideal of the native boundary is the pullback of the
original boundary ideal on the compactification. -/
theorem constantCoverCartierBoundary_eq_comap [FiniteDimensional k E] :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra k KU := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ {d dE : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
      (DE : RelEffCartierDiv cE dE (𝟙 (Spec (.of E)))),
      (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j →
      (boundaryCurveModel cE jE).functionFieldModulus DE =
        Inertia.openSourceBoundaryModulus cE jE →
      modulusCurveIdeal DE = (modulusCurveIdeal D).comap (pullback.snd s c) := by
  intro finiteE baseAlg coeffE d dE D DE hD hDE
  let M := boundaryCurveModel c j
  let N := boundaryCurveModel cE jE
  let W := (AlgebraicGeometry.FiniteEtale.pullback (j ≫ c)).obj (originalConstantFieldCover k E)
  have : PreGaloisCategory.IsConnected W := constantBaseChangeCover_isConnected k E (j ≫ c)
  let fieldAlg : Algebra KU KE := finiteEtaleFunctionFieldAlgebra W
  let groundAlg : Algebra k KE := ((algebraMap E KE).comp (algebraMap k E)).toAlgebra
  have towerE : IsScalarTower k E KE := IsScalarTower.of_algebraMap_eq' rfl
  have towerU : IsScalarTower k KU KE := constantCoverSource_originalCoefficientTower k κ E c j
  have sepE : Algebra.IsSeparable k E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.IsIntegral k E := Algebra.IsIntegral.of_finite k E
  have : FiniteDimensional KU KE := finiteDimensional_functionField_of_finiteEtale_isConnected W
  have : HasPrincipalDivisors E KE :=
    (isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one N.toBase
      N.ffEquiv N.ffEquiv_algebraMap).toHasPrincipalDivisors
  let f : N.C ⟶ M.C := pullback.snd s c
  let p : ZE ⟶ X := pullback.snd s (j ≫ c)
  have hs : IsPullback p (jE ≫ cE) (j ≫ c) s := by
    rw [constantBaseChangeOpen_structure]
    exact (IsPullback.of_hasPullback s (j ≫ c)).flip
  have hp : DenseRange p := finiteEtale_hom_denseRange_of_isConnected W
  have : Surjective s := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective f := inferInstanceAs (Surjective (pullback.snd s c))
  have : IsFiniteEtale f := inferInstanceAs (IsFiniteEtale (pullback.snd s c))
  let hf : DenseRange f := f.surjective.denseRange
  have hgen := constantPullback_functionField_isIntegral_and_adjoin (j ≫ c) p (jE ≫ cE) hs hp
  have : Algebra.IsIntegral KU KE := hgen.1
  let j' : ZE ⟶ N.C := jE
  have : IsOpenImmersion j' := constantBaseChangeOpen_isOpenImmersion k E c j
  let hj' := j'.denseRange_of_isOpenImmersion
  let hj := j.denseRange_of_isOpenImmersion
  have hfield (x : KU) :
      N.ffEquiv (algebraMap KU KE x) = f.denseFieldMap hf (M.ffEquiv x) := by
    apply (j'.denseFieldMap hj').injective
    have hcomp : (j'.denseFieldMap hj').comp (f.denseFieldMap hf) =
        (p.denseFieldMap hp).comp (j.denseFieldMap hj) := by
      rw [functionFieldMap_comp_of_dense, functionFieldMap_comp_of_dense]
      have hh : j' ≫ f = p ≫ j := constantBaseChangeOpen_original k E c j
      congr
    have hN := CurveModel.functionFieldMap_boundaryCurveModel_ffEquiv cE jE (algebraMap KU KE x)
    have hM := CurveModel.functionFieldMap_boundaryCurveModel_ffEquiv c j x
    exact hN.trans ((congrArg (p.denseFieldMap hp) hM).symm.trans
      (DFunLike.congr_fun hcomp (M.ffEquiv x)).symm)
  let I := modulusCurveIdeal D
  let IE := modulusCurveIdeal DE
  let hI := modulusCurveIdeal_isInvertible D
  let hIE := modulusCurveIdeal_isInvertible DE
  have hbase := M.comap_eq_pointIdealProduct_restrictConstants N f hf hfield hgen.2 I hI
  let n := Inertia.openSourceBoundaryModulus cE jE
  let m := Inertia.openSourceBoundaryModulus c j
  have hmod := constantCoverSource_originalBoundaryModulus k κ E c j
  have hdiv :
      (Divisor.pullbackConstants E KE (M.functionFieldModulus D).toDivisor).mapRange Int.toNat rfl =
        N.functionFieldModulus DE := by
    ext v
    have he :=
      @Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top k E KU KE
      inferInstance inferInstance inferInstance inferInstance
      inferInstance coeffE groundAlg towerE baseAlg fieldAlg towerU inferInstance sepE hgen.1
      hgen.2 v
    rw [Finsupp.mapRange_apply, Divisor.pullbackConstants_apply, he, Nat.cast_one, one_mul,
      Modulus.toDivisor_apply, Int.toNat_natCast]
    change M.functionFieldModulus D ((v.forgetConstants (K := k)).restrict KU) =
      N.functionFieldModulus DE v
    rw [hD, hDE]
    calc
      m ((v.forgetConstants (K := k)).restrict KU) =
          reindexAlongPlaces KE m (v.forgetConstants (K := k)) :=
        (reindexAlongPlaces_apply m _).symm
      _ = modulusForgetConstants k E KE n (v.forgetConstants (K := k)) :=
        congrArg (fun q : FunctionField.RayClass.Modulus k KE =>
          q (v.forgetConstants (K := k))) hmod.symm
      _ = n v := modulusForgetConstants_forgetConstants k E KE n v
  change I.comap f = N.pointIdealProduct
    ((Divisor.pullbackConstants E KE (M.functionFieldModulus D).toDivisor).mapRange Int.toNat rfl)
    at hbase
  rw [hdiv] at hbase
  exact (N.eq_pointIdealProduct_cartierModulus IE hIE).trans hbase.symm


/-- Each finite-stage full boundary is the scalar extension of the original
Cartier modulus under the actual comparison of compactifications. -/
theorem constantCoverCartierBoundary_exists_modulusIso [FiniteDimensional k E] :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra k KU := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ {d dE : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
      (DE : RelEffCartierDiv cE dE (𝟙 (Spec (.of E)))),
      (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j →
      (boundaryCurveModel cE jE).functionFieldModulus DE =
        Inertia.openSourceBoundaryModulus cE jE →
      let DL := D.changeBaseOfIdentity s
      let e := pullbackSymmetry s c
      ∃ a : DE.I.subscheme ≅ DL.I.subscheme,
        modulusCurveMap DE ≫ e.hom = a.hom ≫ modulusCurveMap DL := by
  intro finiteE baseAlg coeffE d dE D DE hD hDE DL e
  have hI := constantCoverCartierBoundary_eq_comap k κ E c j D DE hD hDE
  have hJ : modulusCurveIdeal DE = (modulusCurveIdeal DL).comap e.hom := by
    rw [modulusCurveIdeal_changeBaseOfIdentity, ← Scheme.IdealSheafData.comap_comp]
    exact hI.trans (congrArg ((modulusCurveIdeal D).comap ·)
      (pullbackSymmetry_hom_comp_fst s c).symm)
  have hclosedL : IsClosedImmersion (modulusCurveMap DL) := by
    change IsClosedImmersion (DL.I.subschemeι ≫ pullback.fst (pullback.snd c s) (𝟙 _))
    infer_instance
  have hclosedE : IsClosedImmersion (modulusCurveMap DE) := by
    change IsClosedImmersion (DE.I.subschemeι ≫ pullback.fst cE (𝟙 _))
    infer_instance
  exact @CurveModel.exists_modulusIso_of_comap _ _ _ _ e
    (modulusCurveMap DL) (modulusCurveMap DE) hclosedL hclosedE hJ

end OriginalBoundary

section OriginalJacobianPointCoordinates

attribute [local instance] filteredCommGrpHasColimitsOfShape

open scoped CategoryTheory.MonObj

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
  [IsFiniteEtale (Spec.algebraMap k E)] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c]
  {d dE : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (DE : RelEffCartierDiv (constantBaseChangeCompactificationStructure k E c)
    dE (𝟙 (Spec (.of E))))

local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "s" => Spec.algebraMap k E
local notation "cL" => pullback.snd c s
local notation "DL" => D.changeBaseOfIdentity s
local notation "e" => pullbackSymmetry s c
local notation "T" => Over.mk (𝟙 (Spec (CommRingCat.of E)))

local instance originalJacobianNativeSmooth :
    SmoothOfRelativeDimension 1 cE :=
  inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.fst (originalConstantFieldCover k E).hom c))

local instance originalJacobianNativeGeometricallyIntegral :
    GeometricallyIntegral cE :=
  inferInstanceAs (GeometricallyIntegral (pullback.fst (originalConstantFieldCover k E).hom c))

/-- Points of the native Jacobian over the extended field identify with
points of the original group scheme over the same field. -/
def constantCoverOriginalJacobianPointEquiv
    (b : DE.I.subscheme ≅ (DL).I.subscheme)
    (w : modulusCurveMap DE ≫ (e).hom = b.hom ≫ modulusCurveMap DL) :
    (T ⟶ (groupScheme cE DE).X) ≃* (Over.mk s ⟶ (groupScheme c D).X) := by
  have : GeometricallyIntegral cL := inferInstanceAs (GeometricallyIntegral (pullback.snd c s))
  let he : (e).hom ≫ cL = cE := pullbackSymmetry_hom_comp_snd s c
  let jacobianIso := groupSchemeCurveIso cL cE DL DE e he b w
  let g : (groupScheme cL DL).X ≅ (groupScheme cE DE).X :=
    (CommGrp.forget _).mapIso jacobianIso
  let p : (T ⟶ (groupScheme cE DE).X) ≃* (T ⟶ (groupScheme cL DL).X) :=
    { toFun := fun x => x ≫ g.inv
      invFun := fun x => x ≫ g.hom
      left_inv := fun x =>
        (Category.assoc x g.inv g.hom).trans
          ((congrArg (x ≫ ·) g.inv_hom_id).trans (Category.comp_id x))
      right_inv := fun x =>
        (Category.assoc x g.hom g.inv).trans
          ((congrArg (x ≫ ·) g.hom_inv_id).trans (Category.comp_id x))
      map_mul' := fun x y => MonObj.mul_comp x y jacobianIso.inv.hom.hom.hom }
  let V := (Over.map s).obj T
  let a : Over.mk s ≅ V := Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (𝟙 _ ≫ s) = s
    exact (Category.id_comp _).trans (Category.id_comp s))
  let q : (V ⟶ (groupScheme c D).X) ≃* (Over.mk s ⟶ (groupScheme c D).X) :=
    { toFun := fun x => a.hom ≫ x
      invFun := fun x => a.inv ≫ x
      left_inv := fun x => a.inv_hom_id_assoc x
      right_inv := fun x => a.hom_inv_id_assoc x
      map_mul' := fun x y => MonObj.comp_mul a.hom x y }
  exact p.trans ((groupScalarExtensionPointEquiv c D E T).trans q)

/-- A point represented by a rigidified class on the native compactification
identifies with the same rigidified class on the original coefficient test. -/
theorem constantCoverOriginalJacobianPointEquiv_raw
    (b : DE.I.subscheme ≅ (DL).I.subscheme)
    (w : modulusCurveMap DE ≫ (e).hom = b.hom ≫ modulusCurveMap DL)
    (z : modulusPicardZeroSubgroup cL (modulusCurveMap DL) T) :
    let he : (e).hom ≫ cL = cE := pullbackSymmetry_hom_comp_snd s c
    let V := (Over.map s).obj T
    let a : Over.mk s ⟶ V := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ (𝟙 _ ≫ s) = s
      exact (Category.id_comp _).trans (Category.id_comp s))
    let J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))
    let JE := Scheme.fppfTopology.over (Spec (CommRingCat.of E))
    let P := modulusPicardZeroGroupPresheaf c (modulusCurveMap D)
    let PE := modulusPicardZeroGroupPresheaf cE (modulusCurveMap DE)
    let zE := modulusCurveIsoZeroClassesEquiv e he b w T z
    let z0 := ((modulusPicardZeroGroup_divisorScalarExtensionIso (c := c) D E).hom.app
      (op T)).hom z
    constantCoverOriginalJacobianPointEquiv c D DE b w
        ((pointEquiv cE DE T).symm (((toSheafify JE PE).app (op T)).hom zE)) =
      a ≫ (pointEquiv c D V).symm (((toSheafify J P).app (op V)).hom z0) := by
  intro he V a J JE P PE zE z0
  have : GeometricallyIntegral cL := inferInstanceAs (GeometricallyIntegral (pullback.snd c s))
  let jacobianIso := groupSchemeCurveIso cL cE DL DE e he b w
  let g : (groupScheme cL DL).X ≅ (groupScheme cE DE).X :=
    (CommGrp.forget _).mapIso jacobianIso
  let PE' := modulusPicardZeroGroupPresheaf cL (modulusCurveMap DL)
  let pE := (pointEquiv cE DE T).symm (((toSheafify JE PE).app (op T)).hom zE)
  let pL := (pointEquiv cL DL T).symm (((toSheafify JE PE').app (op T)).hom z)
  have h : pL ≫ g.hom = pE := groupSchemeCurveIso_classifies_raw cL cE DL DE e he b w z
  have h' : pE ≫ g.inv = pL := by
    calc
      _ = (pL ≫ g.hom) ≫ g.inv := congrArg (· ≫ g.inv) h.symm
      _ = pL ≫ (g.hom ≫ g.inv) := Category.assoc _ _ _
      _ = pL := (congrArg (pL ≫ ·) g.hom_inv_id).trans (Category.comp_id _)
  change a ≫ groupScalarExtensionPointEquiv c D E T (pE ≫ g.inv) = _
  exact (congrArg (fun x => a ≫ groupScalarExtensionPointEquiv c D E T x) h').trans
    (congrArg (a ≫ ·) (groupScalarExtensionPointEquiv_raw c D T z))

/-- On a specified degree-zero representative, the original point comparison
is the class on the original curve over the literal coefficient test. -/
theorem constantCoverOriginalJacobianPointEquiv_pointOfRawClass
    (b : DE.I.subscheme ≅ (DL).I.subscheme)
    (w : modulusCurveMap DE ≫ (e).hom = b.hom ≫ modulusCurveMap DL)
    (z : modulusPicardZeroSubgroup cE (modulusCurveMap DE) T) :
    let he : (e).hom ≫ cL = cE := pullbackSymmetry_hom_comp_snd s c
    constantCoverOriginalJacobianPointEquiv c D DE b w (pointOfRawClass cE DE z) =
      pointOfRawClass c D (originalCoefficientZeroClass c cE D DE e he b w z) := by
  intro he
  let ε := modulusCurveIsoZeroClassesEquiv e he b w T
  let zL := ε.symm z
  let z0 := ((modulusPicardZeroGroup_divisorScalarExtensionIso (c := c) D E).hom.app
    (op T)).hom zL
  let a := coefficientIdentityTest (K := k) (L := E)
  let p := constantCoverOriginalJacobianPointEquiv c D DE b w
  have h : p (pointOfRawClass cE DE (ε zL)) = a ≫ pointOfRawClass c D z0 :=
    constantCoverOriginalJacobianPointEquiv_raw c D DE b w zL
  exact (congrArg (fun x => p (pointOfRawClass cE DE x)) (ε.apply_symm_apply z).symm).trans
    (h.trans (pointOfRawClass_comp c D a z0))

end OriginalJacobianPointCoordinates

end EtaleFundamentalGroups.Tame
