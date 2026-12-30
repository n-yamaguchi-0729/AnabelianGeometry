/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricPlaceRestriction
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.RationalGeometricPlaceLifts
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedNativeRayRealization
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.NativeGeometricPointCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.Tame.RationalPointFrobenius
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient

/-! # The marked ray comparison at all rational interior places -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open FunctionField.RayClass LocalClassFieldTheory
open AnabelianGeometry.WeightFiltration AnabelianGeometry.FiniteField
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

variable (sigma : Set ℕ)

variable
  (Φ : ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₁ j₁
        (Scheme.genericExtensionMorphism X₁ (SeparableClosure X₁.functionField))).toMonoidHom.ker
    ≃ₜ* ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₂ j₂
        (Scheme.genericExtensionMorphism X₂ (SeparableClosure X₂.functionField))).toMonoidHom.ker)

variable
  (hΦ :
    let t₁ := tameArithmeticProjection k κ c₁ j₁
      (Scheme.genericExtensionMorphism X₁ (SeparableClosure X₁.functionField))
    let t₂ := tameArithmeticProjection k κ c₂ j₂
      (Scheme.genericExtensionMorphism X₂ (SeparableClosure X₂.functionField))
    let Q₁ := ArithmeticQuotient sigma t₁.toMonoidHom.ker
    let Q₂ := ArithmeticQuotient sigma t₂.toMonoidHom.ker
    let p₁ : Q₁ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₁
    let p₂ : Q₂ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₂
    let e : Q₁ ≃* Q₂ := ContinuousMulEquiv.toMulEquiv Φ
    ∀ z : Q₁, p₂.toMonoidHom.toFun (e.toFun z) = p₁.toMonoidHom.toFun z)

variable
  (v : Place κ (Scheme.functionField (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))) ≃
       Place κ (Scheme.functionField (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))))

/-- A finite-stage rational point correspondence determines the ray comparison
for each geometric place lying above a rational interior place. -/
theorem nativeRationalRayFrobenius_of_pointStage
    (F : IntermediateField k κ) [FiniteDimensional k F]
    (hstage : NativeGeometricPointStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v F) :
    NativeRationalRayFrobenius k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v F := by
  unfold NativeRationalRayFrobenius
  intro finiteCardF closureF separableF etaleF WF₁ WF₂ cF₁ cF₂ jF₁ jF₂ KF₁ KF₂
    coefficientF₁ coefficientF₂ presentationF₁ presentationF₂
    rationalF₁ rationalF₂ towerF₁ towerF₂ functionFieldF₁ functionFieldF₂
    principalF₁ principalF₂ curveF₁ curveF₂ finiteTypeF₁ finiteTypeF₂ n₁ n₂ ρF W w hw hrat
  obtain ⟨u, hfrob, hlift⟩ := hstage
  let A := Inertia.rationalPointEquivDegreeOneInteriorPlace cF₁ jF₁
  let B := Inertia.rationalPointEquivDegreeOneInteriorPlace cF₂ jF₂
  let wT : {P : Place F KF₁ // n₁ P = 0 ∧ P.deg = 1} :=
    ⟨w, hw, w.isRational_iff_deg_eq_one.mp hrat⟩
  obtain ⟨p, hp⟩ := A.surjective wT
  let z := B (u p)
  refine ⟨z.val, z.property.1, ?_, ?_⟩
  · have hsource := congrArg (fun a : {P : Place F KF₁ // n₁ P = 0 ∧ P.deg = 1} =>
      arithmeticRayFrobenius n₁ a.val a.property.1) hp
    exact (congrArg ρF hsource).symm.trans (hfrob p).symm
  · let a := A p
    let aR : {P : Place F KF₁ // P.IsRational} :=
      ⟨a.val, a.val.isRational_iff_deg_eq_one.mpr a.property.2⟩
    let zR : {P : Place F KF₂ // P.IsRational} :=
      ⟨z.val, z.val.isRational_iff_deg_eq_one.mpr z.property.2⟩
    have hW := constantCoverRationalGeometricPlaceLift_eq k κ F c₁ j₁ aR W
      (congrArg Subtype.val hp).symm
    have hv : constantCoverRationalGeometricPlaceLift k κ F c₂ j₂ zR = v W :=
      (hlift p).symm.trans (congrArg v hW)
    have hrestrict := constantCoverRationalGeometricPlaceLift_restrict k κ F c₂ j₂ zR
    rw [hv] at hrestrict
    exact hrestrict

end EtaleFundamentalGroups.Tame
