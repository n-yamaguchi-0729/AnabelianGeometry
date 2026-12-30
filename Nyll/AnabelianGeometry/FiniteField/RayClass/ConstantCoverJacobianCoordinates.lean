/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameGeneralizedJacobianKernel
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverArtinTransfer
public import Nyll.AlgebraicCurves.Models.Points.AlgEquivPointPlaceCompHomEqAlgAutSmulPointPlace
public import Nyll.SchemeTheory.FunctionFields.StructureMorphismNaturality
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SourceTower
public import Nyll.JacobianVarieties.Generalized.DivisorClassPointScalarPullback
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverDivisorArtin

/-! # Coordinates on compactifications of actual nested constant covers -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.Limits TopologicalSpace EtaleFundamentalGroups
open AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurves.Models.Proofs

universe u

namespace AlgebraicCurve.CurveModel

attribute [local instance]
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint Scheme.Hom.isDominant_of_isOpenImmersion

/-- The generic chart of a dense open induces its usual function-field map. -/
private theorem genericFieldSourceRingEquiv_comp_open
    {U X : Scheme.{u}} [IsIntegral U] [IsIntegral X]
    (j : U ⟶ X) [IsOpenImmersion j] :
    (genericFieldSourceRingEquiv (U.fromSpecStalk (genericPoint U) ≫ j)).toRingHom =
      j.denseFieldMap j.denseRange_of_isOpenImmersion := by
  have h : CommRingCat.ofHom (genericFieldSourceRingEquiv
      (U.fromSpecStalk (genericPoint U) ≫ j)).toRingHom =
      CommRingCat.ofHom (j.denseFieldMap j.denseRange_of_isOpenImmersion) := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    exact (genericFieldSourceIso_hom_fromSpecStalk
      (U.fromSpecStalk (genericPoint U) ≫ j)).trans
      (Spec_functionFieldMap_fromSpecStalk j j.denseRange_of_isOpenImmersion).symm
  exact congrArg CommRingCat.Hom.hom h

/-- The dense-open function-field map is inverse to the model's specified
generic coordinate. -/
theorem functionFieldMap_boundaryCurveModel_ffEquiv
    {k : Type u} [Field k] [Finite k] {C U : Scheme.{u}}
    [IsIntegral C] [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j] (x : U.functionField) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    j.denseFieldMap j.denseRange_of_isOpenImmersion
      ((Tame.boundaryCurveModel c j).ffEquiv x) = x := by
  intro _
  rw [← genericFieldSourceRingEquiv_comp_open j]
  exact RingEquiv.apply_symm_apply
    (genericFieldSourceRingEquiv (U.fromSpecStalk (genericPoint U) ≫ j)) x

/-- The coordinate of the constant model algebra is pullback along the
projection, also when the projection is given by a different expression. -/
private theorem ffEquiv_constantModelAlgebra_of_projection
    {k L K G : Type u} [Field k] [Field L] [Field K] [Field G]
    [Algebra k L] [Algebra k K] [Algebra L G]
    (M : CurveModel k K) (N : CurveModel L G)
    (e : N.C ≅ pullback M.toBase (specMap k L))
    (f : N.C ⟶ M.C) (h : e.hom ≫ pullback.fst M.toBase (specMap k L) = f)
    (hf : DenseRange f) (x : K) :
    N.ffEquiv ((M.constantModelAlgebra N e).algebraMap x) = f.denseFieldMap hf (M.ffEquiv x) := by
  let g := e.hom ≫ pullback.fst M.toBase (specMap k L)
  have hfield : (FunctionFieldPull.pull g (N.constantProjection_generic M.toBase e)).hom =
      f.denseFieldMap hf :=
    functionFieldPull_eq_of_denseRange h hf _
  change N.ffEquiv (N.ffEquiv.symm ((FunctionFieldPull.pull g
    (N.constantProjection_generic M.toBase e)).hom (M.ffEquiv x))) = _
  rw [N.ffEquiv.apply_symm_apply, hfield]

/-- For a dominant projection with the specified generic-source coordinates,
the geometric model's field map is the generic-source field map. -/
private theorem constantModelAlgebra_eq_functionFieldMap
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {U V : Scheme.{u}} [IsIntegral U] [IsIntegral V]
    [Algebra k U.functionField] [Algebra L V.functionField]
    (M : CurveModel k U.functionField) (N : CurveModel L V.functionField)
    (e : N.C ≅ pullback M.toBase (specMap k L))
    (j : U ⟶ M.C) [IsOpenImmersion j]
    (j' : V ⟶ N.C) [IsOpenImmersion j']
    (r : V ⟶ U) (hr : DenseRange r)
    (h : j' ≫ e.hom ≫ pullback.fst M.toBase (specMap k L) = r ≫ j)
    (hM : ∀ x, j.denseFieldMap j.denseRange_of_isOpenImmersion (M.ffEquiv x) = x)
    (hN : ∀ x, j'.denseFieldMap j'.denseRange_of_isOpenImmersion (N.ffEquiv x) = x)
    (hf : DenseRange (e.hom ≫ pullback.fst M.toBase (specMap k L))) (x : U.functionField) :
    (M.constantModelAlgebra N e).algebraMap x = r.denseFieldMap hr x := by
  let f := e.hom ≫ pullback.fst M.toBase (specMap k L)
  rw [← hN ((M.constantModelAlgebra N e).algebraMap x)]
  refine Eq.trans ?_ (congrArg (r.denseFieldMap hr) (hM x))
  refine (congrArg (j'.denseFieldMap j'.denseRange_of_isOpenImmersion)
    (M.ffEquiv_constantModelAlgebra_of_projection N e f rfl hf x)).trans ?_
  have hcomp : (j'.denseFieldMap j'.denseRange_of_isOpenImmersion).comp
      (f.denseFieldMap hf) = (r.denseFieldMap hr).comp
        (j.denseFieldMap j.denseRange_of_isOpenImmersion) := by
    rw [functionFieldMap_comp_of_dense, functionFieldMap_comp_of_dense]
    change j' ≫ f = r ≫ j at h
    congr
  exact DFunLike.congr_fun hcomp (M.ffEquiv x)

end AlgebraicCurve.CurveModel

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

local notation "UE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "UF" => constantBaseChangeCompactification k F (j ≫ c)
local notation "KE" => Scheme.functionField (UE)
local notation "KF" => Scheme.functionField (UF)
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "cF" => constantBaseChangeCompactificationStructure k F c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "jF" => constantBaseChangeOpen k F c j
local notation "s" =>
  Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (IntermediateField.inclusion hEF)))
local notation "Y" => Limits.pullback cE s
local notation "cY" => pullback.snd cE s
local notation "hY" => constantIntermediatePullbackMap_isPullback k κ E F hEF c
local notation "jY" => jF ≫ Iso.hom (IsPullback.isoPullback hY)
local notation "r" => constantIntermediatePullbackMap k κ E F hEF (j ≫ c)

local instance smallConstantNativeModelGeometricallyIntegral :
    GeometricallyIntegral cE :=
  inferInstanceAs (GeometricallyIntegral (pullback.fst (originalConstantFieldCover k E).hom c))

local instance nestedConstantNativeModelGeometricallyIntegral : GeometricallyIntegral (cY) :=
  inferInstanceAs (GeometricallyIntegral (pullback.snd cE s))

local instance nestedConstantNativeModelIntegral :
    IsIntegral (Y : Scheme.{u}) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (cY)

local instance nestedConstantOpenConnected : PreGaloisCategory.IsConnected (FiniteEtale.mk r) := by
  let W := FiniteEtale.mk r
  have : ConnectedSpace W.left := nestedConstantCover_connected k κ (j ≫ c) F
  exact isConnected_of_connectedSpace_left W

/-- The actual larger open gives the function-field coordinate on the
literal scalar extension of the smaller compactification. -/
def constantCoverCompactificationFieldCoordinate :
    let _ : Algebra F (Y : Scheme.{u}).functionField := (baseToFunctionField (cY)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    (Y : Scheme.{u}).functionField ≃ₐ[F] KF := by
  intro baseAlg openAlg
  let o : UF ⟶ Y := jY
  have : IsIntegral (Y : Scheme) := nestedConstantNativeModelIntegral k κ E F hEF c
  have : IsIntegral UF := constantBaseChangeCompactification_isIntegral k F (j ≫ c)
  have : IsOpenImmersion o := inferInstanceAs (IsOpenImmersion (jY))
  have hcomm : o ≫ (cY) = jF ≫ cF :=
    (Category.assoc jF (Iso.hom (IsPullback.isoPullback hY)) (cY)).trans
      (congrArg (jF ≫ ·) (hY).isoPullback_hom_snd)
  exact AlgEquiv.ofCommutes (e := o.functionFieldRingEquivOfIsOpenImmersion) (fun x => by
    have h := functionFieldMap_comp_baseToFunctionField (cY) o o.denseRange_of_isOpenImmersion
    exact (DFunLike.congr_fun h x).trans
      (congrArg (fun q => baseToFunctionField q x) hcomm))

omit [FiniteDimensional k E] in
/-- The compactification isomorphism from the larger native cover to the
iterated base change respects their specified function-field coordinates. -/
theorem constantCoverCompactificationFieldCoordinate_iso :
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let _ : Algebra F (Y : Scheme.{u}).functionField := (baseToFunctionField (cY)).toAlgebra
    let eF := constantCoverCompactificationFieldCoordinate k κ E F hEF c j
    let M := (CurveModel.ofSmoothProperCurve (cY)).reparametrizeField eF
    let N := boundaryCurveModel cF jF
    let e : constantBaseChangeCompactification k F c ≅ (Y : Scheme.{u}) := (hY).isoPullback
    let _ : IsIntegral (Y : Scheme.{u}) := nestedConstantNativeModelIntegral k κ E F hEF c
    let hf : DenseRange e.hom := e.hom.surjective.denseRange
    ∀ x : KF, N.ffEquiv x = e.hom.denseFieldMap hf (M.ffEquiv x) := by
  intro finiteF coeffF coordF eF M N e integralY hf x
  let o : UF ⟶ N.C := jF
  have : IsIntegral N.C := constantBaseChangeCompactification_isIntegral k F c
  have : IsIntegral UF := constantBaseChangeCompactification_isIntegral k F (j ≫ c)
  have : IsOpenImmersion o := constantBaseChangeOpen_isOpenImmersion k F c j
  let ho : DenseRange o := o.denseRange_of_isOpenImmersion
  apply (o.denseFieldMap ho).injective
  exact (CurveModel.functionFieldMap_boundaryCurveModel_ffEquiv cF jF x).trans
    ((eF.apply_symm_apply x).symm.trans
      (DFunLike.congr_fun (functionFieldMap_comp_of_dense e.hom hf o ho) (M.ffEquiv x)).symm)

omit [Finite k] [FiniteDimensional k E] [FiniteDimensional k F] [IsIntegral C]
  [IsNormalIntegral C] [IsIntegral X] [IsNormalIntegral X] [SmoothOfRelativeDimension 1 c]
  [IsProper c] [GeometricallyIntegral c] [IsOpenImmersion j]
  [GeometricallyConnected (j ≫ c)] in
/-- The dense open and the compactification projections agree in the
original nested covering square. -/
private theorem constantCoverCompactificationOpen_projection :
    (jY) ≫ pullback.fst cE s = r ≫ jE := by
  exact (Category.assoc jF (Iso.hom (IsPullback.isoPullback hY)) (pullback.fst cE s)).trans
    ((congrArg (jF ≫ ·) (hY).isoPullback_hom_fst).trans
      (constantIntermediatePullbackMap_open_isPullback k κ E F hEF c j).w)

omit [FiniteDimensional k F] in
/-- The field inclusion used by the geometric scalar extension is the
original function-field map of the actual nested covering. -/
theorem constantCoverCompactificationFieldCoordinate_algebraMap :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let _ : Algebra F (Y : Scheme.{u}).functionField := (baseToFunctionField (cY)).toAlgebra
    let M := boundaryCurveModel cE jE
    let eF := constantCoverCompactificationFieldCoordinate k κ E F hEF c j
    let N := (CurveModel.ofSmoothProperCurve (cY)).reparametrizeField eF
    ∀ x : KE, (M.constantModelAlgebra N (Iso.refl _)).algebraMap x =
      (finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)).algebraMap x := by
  intro finiteE constantAlgebra coefficientE coefficientF baseAlg M eF N x
  let oE : UE ⟶ M.C := jE
  let oF : UF ⟶ N.C := jY
  have : IsOpenImmersion oE := constantBaseChangeOpen_isOpenImmersion k E c j
  have : IsOpenImmersion oF := inferInstanceAs (IsOpenImmersion (jY))
  have : IsIntegral M.C := constantBaseChangeCompactification_isIntegral k E c
  have : IsIntegral N.C := nestedConstantNativeModelIntegral k κ E F hEF c
  have hr : DenseRange r := finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk r)
  have h := constantCoverCompactificationOpen_projection k κ E F hEF c j
  have hf : DenseRange (pullback.fst cE s) := by
    have hg : DenseRange ((jY) ≫ pullback.fst cE s) :=
      h ▸ (oE.denseRange_of_isOpenImmersion.comp hr oE.continuous)
    exact hg.mono (Set.range_comp_subset_range _ _)
  have hE (z : KE) : oE.denseFieldMap oE.denseRange_of_isOpenImmersion (M.ffEquiv z) = z :=
    CurveModel.functionFieldMap_boundaryCurveModel_ffEquiv cE jE z
  have hF (z : KF) :
      oF.denseFieldMap oF.denseRange_of_isOpenImmersion (N.ffEquiv z) = z :=
    eF.apply_symm_apply z
  have heq : (Iso.refl (Y : Scheme)).hom ≫ pullback.fst cE s = pullback.fst cE s :=
    Category.id_comp _
  exact M.constantModelAlgebra_eq_functionFieldMap N (Iso.refl _) oE oF r hr
    ((congrArg ((jY) ≫ ·) heq).trans h) hE hF (heq.symm ▸ hf) x

/-- On the function field of the actual larger cover, the scalar extension
of any Cartier presentation of the smaller boundary is its boundary modulus. -/
theorem constantCoverCartierBoundary_scalarExtension :
    let _ : Finite E := Module.finite_of_finite k
    let tower := constantCoverSourceTower k κ E F hEF c j
    let _ : Algebra E F := tower.constants
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let _ : Algebra F (Y : Scheme.{u}).functionField := (baseToFunctionField (cY)).toAlgebra
    let M := boundaryCurveModel cE jE
    let eF := constantCoverCompactificationFieldCoordinate k κ E F hEF c j
    let N := (CurveModel.ofSmoothProperCurve (cY)).reparametrizeField eF
    let _ : GeometricallyIntegral M.toBase :=
      smallConstantNativeModelGeometricallyIntegral k κ E c
    let _ : GeometricallyIntegral N.toBase :=
      nestedConstantNativeModelGeometricallyIntegral k κ E F hEF c
    ∀ {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of E)))),
      M.functionFieldModulus D = Inertia.openSourceBoundaryModulus cE jE →
      N.functionFieldModulus (D.changeBaseOfIdentity s) =
        Inertia.openSourceBoundaryModulus cF jF := by
  intro finiteE tower constantAlgebra coefficientE coefficientF baseAlg M eF N geomM geomN d D hD
  let : Algebra KE KF := tower.functionFields
  let : Algebra E KF := tower.smallerConstants
  have : IsScalarTower E F KF := tower.coefficientTower
  have : IsScalarTower E KE KF := tower.functionFieldTower
  have : FiniteDimensional KE KF := tower.finiteFunctionFields
  have : Algebra.IsIntegral KE KF := Algebra.IsIntegral.of_finite KE KF
  have : FiniteDimensional E F := tower.finiteConstants
  have : Algebra.IsSeparable E F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsFiniteEtale (s) := by
    change IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap E F)))
    rw [IsFiniteEtale.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finiteEtale_algebraMap_iff]
    let : Algebra.Etale E F :=
      ⟨.of_isSeparable E F, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    exact ⟨inferInstance, inferInstance⟩
  let f : N.C ⟶ M.C := pullback.fst cE s
  have : IsFiniteEtale f := inferInstanceAs (IsFiniteEtale (pullback.fst cE s))
  have : Surjective (s) := ⟨Function.surjective_to_subsingleton _⟩
  have : IsIntegralHom f := inferInstanceAs (IsIntegralHom (pullback.fst cE s))
  have : Surjective f := inferInstanceAs (Surjective (pullback.fst cE s))
  have hf : DenseRange f := f.surjective.denseRange
  have hfield (x : KE) : N.ffEquiv (algebraMap KE KF x) = f.denseFieldMap hf (M.ffEquiv x) := by
    have hAlg := constantCoverCompactificationFieldCoordinate_algebraMap k κ E F hEF c j x
    change (M.constantModelAlgebra N (Iso.refl _)).algebraMap x = algebraMap KE KF x at hAlg
    exact (congrArg N.ffEquiv hAlg.symm).trans
      (M.ffEquiv_constantModelAlgebra_of_projection N (Iso.refl _) f (Category.id_comp f) hf x)
  have : Finite F := Module.finite_of_finite k
  have : HasPrincipalDivisors F KF :=
    (isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one N.toBase
      N.ffEquiv N.ffEquiv_algebraMap).toHasPrincipalDivisors
  ext w
  have hw := M.functionFieldModulus_apply_of_constantPullback N f hf hfield
    tower.generatesFunctionField D (D.changeBaseOfIdentity s)
    (modulusCurveIdeal_changeBaseOfIdentity M.toBase D) w
  have h := constantCoverSourceTower_boundaryModulus_apply k κ E F hEF c j w
  exact hw.trans ((congrArg (fun m : Modulus E KE => m (tower.restrictPlace w)) hD).trans h.symm)

section JacobianPoints

open scoped CategoryTheory.MonObj

/-- The divisor conorm in the scalar comparison of compactifications is
the original conorm on the dense open of the finite constant cover. -/
theorem constantCoverDivisorConorm_eq_scalarPullback :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let tower := constantCoverSourceTower k κ E F hEF c j
    let _ : Algebra E F := tower.constants
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let _ : Algebra F (Y : Scheme.{u}).functionField := (baseToFunctionField (cY)).toAlgebra
    let M := boundaryCurveModel cE jE
    let eF := constantCoverCompactificationFieldCoordinate k κ E F hEF c j
    let N := (CurveModel.ofSmoothProperCurve (cY)).reparametrizeField eF
    ∀ [HasPrincipalDivisors F KF] (A : Divisor E KE),
    let _ : Algebra KE KF := M.constantModelAlgebra N (Iso.refl _)
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower E KE KF :=
      M.constantModel_isScalarTower N (Iso.refl _) (Category.id_comp _)
    let _ : FiniteDimensional E F := tower.finiteConstants
    let hExt := M.constantModel_isIntegral_and_adjoin N (Iso.refl _) (Category.id_comp _)
    let _ : Algebra.IsIntegral KE KF := hExt.1
    Divisor.pullbackConstants F KF A = constantCoverDivisorConorm k κ E F hEF c j A := by
  intro finiteE finiteF tower constants coeffE coeffF base M eF N principalF A
    fieldAlg ground towerF towerE finite hExt integral
  ext w
  have hgeom := Divisor.pullbackConstants_apply A w
  have e := Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top
    (K := E) hExt.2 w
  rw [e, Nat.cast_one, one_mul] at hgeom
  have hn := constantCoverDivisorConorm_apply k κ E F hEF c j A w
  have hv : w.restrictConstants KE = tower.restrictPlace w := by
    apply Place.ext
    ext x
    change (algebraMap KE KF x ∈ w.toValuationSubring) ↔
      (tower.functionFields.algebraMap x ∈ w.toValuationSubring)
    have hAlg : algebraMap KE KF x = tower.functionFields.algebraMap x :=
      constantCoverCompactificationFieldCoordinate_algebraMap k κ E F hEF c j x
    exact Iff.of_eq (congrArg (fun y : KF => y ∈ w.toValuationSubring) hAlg)
  exact hgeom.trans ((congrArg (fun v : Place E KE => A v) hv).trans hn.symm)

/-- The scalar extension of a generalized Jacobian point represented by
a degree-zero divisor is represented by the native conorm of that divisor. -/
theorem constantCoverCartierPoint_scalarExtension_onDivisor :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let tower := constantCoverSourceTower k κ E F hEF c j
    let _ : Algebra E F := tower.constants
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let _ : Algebra F (Y : Scheme.{u}).functionField := (baseToFunctionField (cY)).toAlgebra
    let M := boundaryCurveModel cE jE
    let eF := constantCoverCompactificationFieldCoordinate k κ E F hEF c j
    let N := (CurveModel.ofSmoothProperCurve (cY)).reparametrizeField eF
    let _ : GeometricallyIntegral M.toBase :=
      smallConstantNativeModelGeometricallyIntegral k κ E c
    let _ : GeometricallyIntegral N.toBase :=
      nestedConstantNativeModelGeometricallyIntegral k κ E F hEF c
    ∀ [HasPrincipalDivisors F KF]
      {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of E))))
      (A : (M.functionFieldModulus D).divAwayZero),
    let DL := D.changeBaseOfIdentity s
    let T := Over.mk (𝟙 (Spec (.of F)))
    let a : (Over.map s).obj T ⟶ Over.mk (𝟙 (Spec (.of E))) :=
      Over.homMk s ((Category.comp_id _).trans (Category.id_comp _).symm)
    ∃ B : (N.functionFieldModulus DL).divAwayZero,
      B.val = constantCoverDivisorConorm k κ E F hEF c j A.val ∧
        groupScalarExtensionPointEquiv M.toBase D F T
          (N.divisorClassPoint DL ((N.functionFieldModulus DL).mkZero B)) =
          a ≫ M.divisorClassPoint D ((M.functionFieldModulus D).mkZero A) := by
  intro finiteE finiteF tower constants coeffE coeffF base M eF N geomM geomN
    principalF d D A DL T a
  have : FiniteDimensional E F := tower.finiteConstants
  have : IsCurveOver E KE :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one M.toBase
      M.ffEquiv M.ffEquiv_algebraMap
  let : Algebra E M.C.functionField := M.functionFieldAlgebra
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : Algebra.EssFiniteType E KE :=
    (Algebra.EssFiniteType.iff_of_algEquiv M.ffAlgEquiv.symm).mp
      (essFiniteType_functionField M.toBase)
  have hC : ConstantsAreBase E KE := by
    let Λ := AlgebraicClosure E
    obtain ⟨KΛ, _, _, _, _, MΛ, eΛ, heΛ⟩ :=
      exists_curveModel_iso_pullback_of_isAlgClosed E M.toBase Λ (specMap E Λ)
    exact M.constantsAreBase_of_constantModel MΛ eΛ heΛ
  obtain ⟨B, hB, hpoint⟩ := M.divisorClassPoint_constantPullback D hC A eF
  have hConorm := constantCoverDivisorConorm_eq_scalarPullback k κ E F hEF c j A.val
  exact ⟨B, hB.trans hConorm, hpoint⟩

end JacobianPoints

end EtaleFundamentalGroups.Tame
