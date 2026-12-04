/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverJacobianArtin
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverTransferInjective
public import Nyll.JacobianVarieties.Generalized.DivisorClassPointCurveIso
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameBoundaryJacobianAbel

/-! # Artin transfer on the two native constant-cover Jacobians -/

public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.GeneralizedJacobian CategoryTheory
open FunctionField.RayClass

open scoped CategoryTheory.MonObj

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The Artin value of a rational point is independent of the compactification
and Cartier presentation under the isomorphism respecting their coordinates. -/
theorem jacobianPointRayArtinEquiv_curveIso
    {k F : Type u} [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    (M N : CurveModel k F) [GeometricallyIntegral M.toBase] [GeometricallyIntegral N.toBase]
    {d d' : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of k))))
    (D' : RelEffCartierDiv N.toBase d' (𝟙 (Spec (.of k))))
    (e : N.C ≅ M.C) (he : e.hom ≫ M.toBase = N.toBase)
    (a : D'.I.subscheme ≅ D.I.subscheme)
    (hw : modulusCurveMap D' ≫ e.hom = a.hom ≫ modulusCurveMap D)
    (hf : ∀ x : F, N.ffEquiv x =
      e.hom.functionFieldMap e.hom.surjective.denseRange (M.ffEquiv x))
    (m : Modulus k F) (hD : M.functionFieldModulus D = m)
    (hD' : N.functionFieldModulus D' = m)
    (P : Over.mk (𝟙 (Spec (.of k))) ⟶ (groupScheme M.toBase D).X) :
    (N.jacobianPointRayArtinEquiv D' m hD' N.constantsAreBase_of_geometricallyIntegral
      (P ≫ (groupSchemeCurveIso M.toBase N.toBase D D' e he a hw).hom.hom.hom.hom)).val =
    (M.jacobianPointRayArtinEquiv D m hD M.constantsAreBase_of_geometricallyIntegral P).val := by
  have hCM := M.constantsAreBase_of_geometricallyIntegral
  have hCN := N.constantsAreBase_of_geometricallyIntegral
  obtain ⟨A, hA⟩ := M.divisorClassPoint_mkZero_surjective D hCM P
  obtain ⟨B, hB, hP⟩ := M.divisorClassPoint_curveIso_mkZero N D D' e he a hw hf A
  rw [← hA, hP, M.jacobianPointRayArtinEquiv_mkZero D m hD hCM,
    N.jacobianPointRayArtinEquiv_mkZero D' m hD' hCN]
  exact congrArg (fun C : m.divAway => Additive.toMul (divisorAwayArtin m C)) (Subtype.ext hB)

end AlgebraicCurve.CurveModel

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

/-- Transfer of Artin values expressed on the native compactifications at
both stages, using the actual isomorphism of the full boundary schemes. -/
theorem constantCoverJacobianPointArtin_nativeTransfer :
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
    let O := boundaryCurveModel cF jF
    let _ : GeometricallyIntegral O.toBase :=
      smallConstantNativeModelGeometricallyIntegral k κ F c
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE] [FunctionField E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF] [FunctionField F KF]
      {d dF : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of E))))
      (DF : RelEffCartierDiv O.toBase dF (𝟙 (Spec (.of F))))
      (hD : M.functionFieldModulus D = mE) (hDF : O.functionFieldModulus DF = mF),
    let DL := D.changeBaseOfIdentity s
    let e : O.C ≅ N.C :=
      (constantIntermediatePullbackMap_isPullback k κ E F hEF c).isoPullback
    let he : e.hom ≫ N.toBase = O.toBase :=
      (constantIntermediatePullbackMap_isPullback k κ E F hEF c).isoPullback_hom_snd
    let T := Over.mk (𝟙 (Spec (.of F)))
    let a : (Over.map s).obj T ⟶ Over.mk (𝟙 (Spec (.of E))) :=
      Over.homMk s ((Category.comp_id _).trans (Category.id_comp _).symm)
    ∃ b : DF.I.subscheme ≅ DL.I.subscheme,
      ∃ w : modulusCurveMap DF ≫ e.hom = b.hom ≫ modulusCurveMap DL,
        ∀ P : Over.mk (𝟙 (Spec (.of E))) ⟶ (groupScheme M.toBase D).X,
        let PL := (groupScalarExtensionPointEquiv M.toBase D F T).symm (a ≫ P)
        let PF := PL ≫ (groupSchemeCurveIso N.toBase O.toBase DL DF e he b w).hom.hom.hom.hom
        constantCoverRayTransfer k κ E c j Ω F hEF
            (tameBoundaryJacobianRayEquiv cE jE D hD P).val =
          (tameBoundaryJacobianRayEquiv cF jF DF hDF PF).val := by
  intro finiteE finiteF tower constants coeffE coeffF base M eF N geomM geomN
    curveE curveF essE essF O geomO ratE towerE funE ratF towerF funF d dF D DF hD hDF DL e he T a
  have hDL := constantCoverCartierBoundary_scalarExtension k κ E F hEF c j D hD
  have hf := constantCoverCompactificationFieldCoordinate_iso k κ E F hEF c j
  obtain ⟨b, w⟩ := N.exists_modulusIso_curveIso_of_modulus O DL DF e hf (hDF.trans hDL.symm)
  refine ⟨b, w, ?_⟩
  intro P PL PF
  have h₁ := constantCoverJacobianPointArtin_transfer k κ E F hEF c j Ω D hD P
  have h₂ := N.jacobianPointRayArtinEquiv_curveIso O DL DF e he b w hf mF hDL hDF PL
  exact h₁.trans h₂.symm

/-- Transfer on the native Jacobian point groups, in the Artin coordinates
of their specified Cartier moduli. -/
def constantCoverJacobianPointTransfer :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE :=
      (@baseToFunctionField E _ (ZE) (artinSourceEIntegral k κ E c j) (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF :=
      (@baseToFunctionField F _ (ZF) (artinSourceFIntegral k κ F c j) (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF]
      {d dF : ℕ} (D : RelEffCartierDiv cE d (𝟙 (Spec (.of E))))
      (DF : RelEffCartierDiv cF dF (𝟙 (Spec (.of F))))
      (_hD : (boundaryCurveModel cE jE).functionFieldModulus D = mE)
      (_hDF : (boundaryCurveModel cF jF).functionFieldModulus DF = mF),
      (Over.mk (𝟙 (Spec (.of E))) ⟶ (groupScheme cE D).X) →*
        (Over.mk (𝟙 (Spec (.of F))) ⟶ (groupScheme cF DF).X) := by
  intro finiteE finiteF coeffE coeffF ratE towerE ffE principalE ratF towerF ffF principalF
    d dF D DF hD hDF
  let A := tameBoundaryJacobianRayEquiv cE jE D hD
  let B := tameBoundaryJacobianRayEquiv cF jF DF hDF
  let t := constantCoverRayTransfer k κ E c j Ω F hEF
  have ht := (constantCoverRayTransfer_degree_and_injective k κ E F hEF c j Ω).1
  let t₀ := (t.toMonoidHom.comp (rayAbelianDegree mE).ker.subtype).codRestrict
    (rayAbelianDegree mF).ker (fun a => (ht a.val).trans a.property)
  exact B.symm.toMonoidHom.comp (t₀.comp A.toMonoidHom)

/-- In Artin coordinates the Jacobian homomorphism is the native ray transfer. -/
theorem constantCoverJacobianPointTransfer_artin :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE :=
      (@baseToFunctionField E _ (ZE) (artinSourceEIntegral k κ E c j) (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF :=
      (@baseToFunctionField F _ (ZF) (artinSourceFIntegral k κ F c j) (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF]
      {d dF : ℕ} (D : RelEffCartierDiv cE d (𝟙 (Spec (.of E))))
      (DF : RelEffCartierDiv cF dF (𝟙 (Spec (.of F))))
      (hD : (boundaryCurveModel cE jE).functionFieldModulus D = mE)
      (hDF : (boundaryCurveModel cF jF).functionFieldModulus DF = mF)
      (P : Over.mk (𝟙 (Spec (.of E))) ⟶ (groupScheme cE D).X),
    (tameBoundaryJacobianRayEquiv cF jF DF hDF
      (constantCoverJacobianPointTransfer k κ E F hEF c j Ω D DF hD hDF P)).val =
      constantCoverRayTransfer k κ E c j Ω F hEF
        (tameBoundaryJacobianRayEquiv cE jE D hD P).val := by
  intro finiteE finiteF coeffE coeffF ratE towerE ffE principalE ratF towerF ffF principalF
    d dF D DF hD hDF P
  let B := tameBoundaryJacobianRayEquiv cF jF DF hDF
  exact congrArg Subtype.val (B.apply_symm_apply _)

/-- The Artin-defined homomorphism on point groups equals the actual scalar
extension followed by the isomorphism of the full boundary Jacobians. -/
theorem constantCoverJacobianPointTransfer_eq_scalarExtension :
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
    let O := boundaryCurveModel cF jF
    let _ : GeometricallyIntegral O.toBase :=
      smallConstantNativeModelGeometricallyIntegral k κ F c
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF]
      {d dF : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of E))))
      (DF : RelEffCartierDiv O.toBase dF (𝟙 (Spec (.of F))))
      (hD : M.functionFieldModulus D = mE) (hDF : O.functionFieldModulus DF = mF),
    let DL := D.changeBaseOfIdentity s
    let e : O.C ≅ N.C :=
      (constantIntermediatePullbackMap_isPullback k κ E F hEF c).isoPullback
    let he : e.hom ≫ N.toBase = O.toBase :=
      (constantIntermediatePullbackMap_isPullback k κ E F hEF c).isoPullback_hom_snd
    let T := Over.mk (𝟙 (Spec (.of F)))
    let a : (Over.map s).obj T ⟶ Over.mk (𝟙 (Spec (.of E))) :=
      Over.homMk s ((Category.comp_id _).trans (Category.id_comp _).symm)
    ∃ b : DF.I.subscheme ≅ DL.I.subscheme,
      ∃ w : modulusCurveMap DF ≫ e.hom = b.hom ≫ modulusCurveMap DL,
        ∀ P : Over.mk (𝟙 (Spec (.of E))) ⟶ (groupScheme M.toBase D).X,
        let PL := (groupScalarExtensionPointEquiv M.toBase D F T).symm (a ≫ P)
        let PF := PL ≫ (groupSchemeCurveIso N.toBase O.toBase DL DF e he b w).hom.hom.hom.hom
        constantCoverJacobianPointTransfer k κ E F hEF c j Ω D DF hD hDF P = PF := by
  intro finiteE finiteF tower constants coeffE coeffF base M eF N geomM geomN
    curveE curveF essE essF O geomO ratE towerE funE pdE ratF towerF funF pdF
    d dF D DF hD hDF DL e he T a
  obtain ⟨b, w, ht⟩ := constantCoverJacobianPointArtin_nativeTransfer k κ E F hEF c j Ω D DF hD hDF
  refine ⟨b, w, ?_⟩
  intro P PL PF
  apply (tameBoundaryJacobianRayEquiv cF jF DF hDF).injective
  apply Subtype.ext
  exact (constantCoverJacobianPointTransfer_artin k κ E F hEF c j Ω D DF hD hDF P).trans (ht P)

end JacobianArtin

end EtaleFundamentalGroups.Tame
