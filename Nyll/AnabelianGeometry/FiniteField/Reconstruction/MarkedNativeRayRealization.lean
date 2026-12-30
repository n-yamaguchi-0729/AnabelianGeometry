module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SourceTower
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CoefficientFieldDescent
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricFieldEquivalence
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenSchemeDescent
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantExtensionDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FiniteConstantFieldIsomorphism

/-! # Realization of a marked isomorphism on native ray groups -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section OriginalNativeCuspRayUnits

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve

open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration

open AlgebraicCurve FunctionField.RayClass LocalClassFieldTheory

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

open TopologicalSpace

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

local notation "B₂" => GeometricBoundaryPoint k κ c₂ j₂

local notation "S₁" => OriginalGeometricBoundaryPlace k κ c₁ j₁

local notation "S₂" => OriginalGeometricBoundaryPlace k κ c₂ j₂

local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)

local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

local notation "x₁" => X₁.genericExtensionMorphism Ω₁

local notation "x₂" => X₂.genericExtensionMorphism Ω₂

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

open scoped BigOperators

/-- The rational presentation and divisor properties of a literal constant cover. -/
structure ConstantCoverRayFieldData (E K : Type) [Field E] [Field K]
    (coefficient : Algebra E K) where
  /-- The separating rational parameter of the actual function field. -/
  rational : Algebra (RatFunc E) K
  /-- The rational presentation respects the finite constants. -/
  tower :
    letI := coefficient
    letI := rational
    IsScalarTower E (RatFunc E) K
  /-- The function field is finite over the chosen rational field. -/
  functionField : letI := rational; FunctionField E K
  /-- The principal divisor theory of the actual function field. -/
  principal : letI := coefficient; HasPrincipalDivisors E K
  /-- The field is a curve over its finite constants. -/
  curve : letI := coefficient; IsCurveOver E K
  /-- The field is essentially of finite type over its constants. -/
  finiteType : letI := coefficient; Algebra.EssFiniteType E K

/-- Use the function field and structural map of the actual constant cover
for every ray modulus, Artin map and change of constants. -/
@[expose] noncomputable def constantCoverRayFieldData
    (E : IntermediateField k κ) [FiniteDimensional k E]
    [IsFiniteEtale (Spec.algebraMap k E)]
    {C X : Scheme} [IsIntegral X] [IsNormalIntegral X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)] :
    let W := constantBaseChangeCompactification k E (j ≫ c)
    let f := constantBaseChangeOpen k E c j ≫ constantBaseChangeCompactificationStructure k E c
    ConstantCoverRayFieldData E W.functionField (baseToFunctionField f).toAlgebra := by
  intro W f
  have : Finite E := Module.finite_of_finite k
  let : Algebra E W.functionField := (baseToFunctionField f).toAlgebra
  let p := W.fromSpecStalk (genericPoint W)
  have hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap E W.functionField)) :=
    fromSpecStalk_genericPoint_comp_base f
  let A := CurveModel.genericFieldSourceRatFuncAlgebra f p hp
  let : Algebra (RatFunc E) W.functionField := A.val
  have := A.property.1
  have := A.property.2.1
  exact ⟨A.val, A.property.1, A.property.2.1,
    CurveModel.genericFieldSource_hasPrincipalDivisors f p hp,
    FunctionField.isCurveOver E W.functionField, FunctionField.essFiniteType E W.functionField⟩

/-- At one actual finite constant stage, the descended field equivalence gives
its place map and realizes the ray class map of the original marking. -/
@[expose] def NativeConstantCoverRayRealization
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (E : IntermediateField k κ) [FiniteDimensional k E] : Prop :=
  have _ : Finite E := Module.finite_of_finite k
  have _ : IsAlgClosure E κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have _ : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let WE₁ := CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))
    (originalConstantFieldCover k E)
  let WE₂ := CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))
    (originalConstantFieldCover k E)
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let _ : Algebra E WE₁.left.functionField :=
    (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let _ : Algebra E WE₂.left.functionField :=
    (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let presentationE₁ := constantCoverRayFieldData k κ E c₁ j₁
  let presentationE₂ := constantCoverRayFieldData k κ E c₂ j₂
  let _ : Algebra (RatFunc E) WE₁.left.functionField := presentationE₁.rational
  let _ : Algebra (RatFunc E) WE₂.left.functionField := presentationE₂.rational
  have _ := presentationE₁.tower
  have _ := presentationE₂.tower
  have _ := presentationE₁.functionField
  have _ := presentationE₂.functionField
  have _ := presentationE₁.principal
  have _ := presentationE₂.principal
  have _ := presentationE₁.curve
  have _ := presentationE₂.curve
  have _ := presentationE₁.finiteType
  have _ := presentationE₂.finiteType
  let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  let ρ := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  ∃ (σE : E ≃+* E)
    (e : WE₁.left.functionField ≃+* WE₂.left.functionField)
    (vE : Place E WE₁.left.functionField ≃ Place E WE₂.left.functionField),
    (∀ a, σ (algebraMap E κ a) = algebraMap E κ (σE a)) ∧
    (∀ z, constantCoverGeometricFunctionFieldMap k κ E c₂ j₂ (e z) =
      ψ (constantCoverGeometricFunctionFieldMap k κ E c₁ j₁ z)) ∧
    (∀ a, e (algebraMap E WE₁.left.functionField a) =
      algebraMap E WE₂.left.functionField (σE a)) ∧
    (∀ P, (vE P).toValuationSubring =
      P.toValuationSubring.comap e.symm.toRingHom) ∧
    (∀ P z, (vE P).ord (e z) = P.ord z) ∧
    (∀ P, (vE P).deg = P.deg) ∧
    (∀ W, vE (constantCoverGeometricPlaceRestrict k κ E c₁ j₁ W) =
      constantCoverGeometricPlaceRestrict k κ E c₂ j₂ (v W)) ∧
    ∃ hmod : ∀ P, m₂ (vE P) = m₁ P,
      (∀ (P : Place E WE₁.left.functionField) (hP : m₁ P = 0),
        ρ (arithmeticRayFrobenius m₁ P hP) =
          arithmeticRayFrobenius m₂ (vE P) ((hmod P).trans hP)) ∧
      ∀ (a : SeparableClosure WE₁.left.functionField ≃+*
          SeparableClosure WE₂.left.functionField)
        (ha : ∀ z, a (algebraMap WE₁.left.functionField
            (SeparableClosure WE₁.left.functionField) z) =
          algebraMap WE₂.left.functionField
            (SeparableClosure WE₂.left.functionField) (e z))
        (z : localAbsoluteAbelianProfinite WE₁.left.functionField),
        ρ (QuotientGroup.mk' (artinRaySubgroup m₁) z) =
          QuotientGroup.mk' (artinRaySubgroup m₂)
            (FunctionField.nativeFieldIsoAbelianEquiv e a ha z)

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- At a stage covered by the cofinal comparison, specialize the marked
Frobenius equality to a rational interior place and identify its geometric lift. -/
private theorem nativeConstantRationalPlace_matches_geometric_of_le
    (sigma : Set ℕ) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ ringChar k)
    (hr : 3 ≤ Nat.card B₁) (hthree₂ : 3 ≤ Nat.card B₂)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (D : IntermediateField k κ) [FiniteDimensional k D] :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∀ (ε : semilocalUnits D₁ ≃* semilocalUnits D₂),
      NativeGeometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v ε D →
      ∀ (F : IntermediateField k κ) [FiniteDimensional k F] (_ : D ≤ F),
        have _ : Finite F := Module.finite_of_finite k
        have _ : IsAlgClosure F κ :=
          ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
        have _ : IsSepClosure F κ :=
          ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
        have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
          constantField_specMap_isFiniteEtale k F
        let WF₁ := CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))
          (originalConstantFieldCover k F)
        let WF₂ := CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))
          (originalConstantFieldCover k F)
        let cF₁ := constantBaseChangeCompactificationStructure k F c₁
        let cF₂ := constantBaseChangeCompactificationStructure k F c₂
        let jF₁ := constantBaseChangeOpen k F c₁ j₁
        let jF₂ := constantBaseChangeOpen k F c₂ j₂
        let KF₁ := WF₁.left.functionField
        let KF₂ := WF₂.left.functionField
        let _ : Algebra F KF₁ := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
        let _ : Algebra F KF₂ := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
        let presentationF₁ := constantCoverRayFieldData k κ F c₁ j₁
        let presentationF₂ := constantCoverRayFieldData k κ F c₂ j₂
        let _ : Algebra (RatFunc F) KF₁ := presentationF₁.rational
        let _ : Algebra (RatFunc F) KF₂ := presentationF₂.rational
        have _ := presentationF₁.tower
        have _ := presentationF₂.tower
        have _ := presentationF₁.functionField
        have _ := presentationF₂.functionField
        have _ := presentationF₁.principal
        have _ := presentationF₂.principal
        have _ := presentationF₁.curve
        have _ := presentationF₂.curve
        have _ := presentationF₁.finiteType
        have _ := presentationF₂.finiteType
        let n₁ := Inertia.openSourceBoundaryModulus cF₁ jF₁
        let eF := constantCoverRayRationalPlaceEquiv k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          hr hthree₂ ℓ (ringChar k) hℓ hℓp
        ∀ W : Place κ (Y₁).functionField,
          let w := constantCoverGeometricPlaceRestrict k κ F c₁ j₁ W
          ∀ (hw : n₁ w = 0) (hrat : w.IsRational),
            let wT : {P : Place F KF₁ // n₁ P = 0 ∧ P.deg = 1} :=
              ⟨w, hw, w.isRational_iff_deg_eq_one.mp hrat⟩
            let z := (eF wT).val
            constantCoverGeometricPlaceRestrict k κ F c₂ j₂ (v W) = z := by
  intro originalCoefficient₁ originalCoefficient₂ D₁ D₂ ε hNative F finiteF hDF
    finiteCardF closureF separableF etaleF WF₁ WF₂ cF₁ cF₂ jF₁ jF₂ KF₁ KF₂
    coefficientF₁ coefficientF₂ presentationF₁ presentationF₂
    rationalF₁ rationalF₂ towerF₁ towerF₂ functionFieldF₁ functionFieldF₂
    principalF₁ principalF₂ curveF₁ curveF₂ finiteTypeF₁ finiteTypeF₂ n₁ eF W w hw hrat wT z
  classical
  let n₂ := Inertia.openSourceBoundaryModulus cF₂ jF₂
  obtain ⟨sF, hzF, _, hfrobF, hliftF, _, _⟩ := hNative F hDF
  let wS : rationalPlaceSupport F KF₁ :=
    ⟨w, (mem_rationalPlaceSupport F KF₁ w).mpr wT.property.2⟩
  have hz : n₂ (sF wS).val = 0 := (hzF wS).mp hw
  have hdegree : ((sF wS).val.deg : ℤ) < ∑ P ∈ n₂.support, (P.deg : ℤ) := by
    rw [(mem_rationalPlaceSupport F KF₂ (sF wS).val).mp (sF wS).property]
    exact constantCoverSource_boundaryDegree_gt_one k κ F c₂ j₂ hthree₂
  have hFrob := constantCoverRayRationalPlaceEquiv_frobenius
    k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    hr hthree₂ ℓ (ringChar k) hℓ hℓp wT
  have hsame := eq_of_arithmeticRayFrobenius_eq_of_support_degree n₂ z (sF wS).val
    (eF wT).property.1 hz hdegree (hFrob.trans (hfrobF wS hw))
  have hW := constantCoverRationalGeometricPlaceLift_eq k κ F c₁ j₁ ⟨w, hrat⟩ W rfl
  let zR : {P : Place F KF₂ // P.IsRational} :=
    ⟨(sF wS).val, (sF wS).val.isRational_iff_deg_eq_one.mpr
      ((mem_rationalPlaceSupport F KF₂ (sF wS).val).mp (sF wS).property)⟩
  have hlift : constantCoverRationalGeometricPlaceLift k κ F c₂ j₂ zR = v W :=
    (hliftF wS).symm.trans (congrArg (fun P => v P) hW)
  have hrestrict := constantCoverRationalGeometricPlaceLift_restrict k κ F c₂ j₂ zR
  rw [hlift] at hrestrict
  exact hrestrict.trans hsame.symm

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- A rational interior place matched by the marked ray map gives the
same geometric place as the cofinal comparison. -/
private theorem nativeConstantRationalPlace_matches_geometric
    (sigma : Set ℕ) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ ringChar k)
    (hr : 3 ≤ Nat.card B₁) (hthree₂ : 3 ≤ Nat.card B₂)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (D : IntermediateField k κ) [FiniteDimensional k D] :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∀ (ε : semilocalUnits D₁ ≃* semilocalUnits D₂),
      NativeGeometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v ε D →
      ∀ (F : IntermediateField k κ) [FiniteDimensional k F],
        have _ : Finite F := Module.finite_of_finite k
        have _ : IsAlgClosure F κ :=
          ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
        have _ : IsSepClosure F κ :=
          ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
        have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
          constantField_specMap_isFiniteEtale k F
        let WF₁ := CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))
          (originalConstantFieldCover k F)
        let WF₂ := CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))
          (originalConstantFieldCover k F)
        let cF₁ := constantBaseChangeCompactificationStructure k F c₁
        let cF₂ := constantBaseChangeCompactificationStructure k F c₂
        let jF₁ := constantBaseChangeOpen k F c₁ j₁
        let jF₂ := constantBaseChangeOpen k F c₂ j₂
        let KF₁ := WF₁.left.functionField
        let KF₂ := WF₂.left.functionField
        let _ : Algebra F KF₁ := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
        let _ : Algebra F KF₂ := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
        let presentationF₁ := constantCoverRayFieldData k κ F c₁ j₁
        let presentationF₂ := constantCoverRayFieldData k κ F c₂ j₂
        let _ : Algebra (RatFunc F) KF₁ := presentationF₁.rational
        let _ : Algebra (RatFunc F) KF₂ := presentationF₂.rational
        have _ := presentationF₁.tower
        have _ := presentationF₂.tower
        have _ := presentationF₁.functionField
        have _ := presentationF₂.functionField
        have _ := presentationF₁.principal
        have _ := presentationF₂.principal
        have _ := presentationF₁.curve
        have _ := presentationF₂.curve
        have _ := presentationF₁.finiteType
        have _ := presentationF₂.finiteType
        let n₁ := Inertia.openSourceBoundaryModulus cF₁ jF₁
        let eF := constantCoverRayRationalPlaceEquiv k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          hr hthree₂ ℓ (ringChar k) hℓ hℓp
        ∀ W : Place κ (Y₁).functionField,
          let w := constantCoverGeometricPlaceRestrict k κ F c₁ j₁ W
          ∀ (hw : n₁ w = 0) (hrat : w.IsRational),
            let wT : {P : Place F KF₁ // n₁ P = 0 ∧ P.deg = 1} :=
              ⟨w, hw, w.isRational_iff_deg_eq_one.mp hrat⟩
            let z := (eF wT).val
            constantCoverGeometricPlaceRestrict k κ F c₂ j₂ (v W) = z := by
  intro originalCoefficient₁ originalCoefficient₂ D₁ D₂ ε hNative F finiteF
    finiteCardF closureF separableF etaleF WF₁ WF₂ cF₁ cF₂ jF₁ jF₂ KF₁ KF₂
    coefficientF₁ coefficientF₂ presentationF₁ presentationF₂
    rationalF₁ rationalF₂ towerF₁ towerF₂ functionFieldF₁ functionFieldF₂
    principalF₁ principalF₂ curveF₁ curveF₂ finiteTypeF₁ finiteTypeF₂ n₁ eF W w hw hrat wT z
  classical
  let H : IntermediateField k κ := F ⊔ D
  have hFH : F ≤ H := le_sup_left
  have hDH : D ≤ H := le_sup_right
  have : FiniteDimensional k H := inferInstance
  have : Finite H := Module.finite_of_finite k
  have : IsAlgClosure H κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) H⟩
  have : IsSepClosure H κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k H κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
    constantField_specMap_isFiniteEtale k H
  let WH₁ := (pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k H)
  let WH₂ := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k H)
  let cH₁ := constantBaseChangeCompactificationStructure k H c₁
  let cH₂ := constantBaseChangeCompactificationStructure k H c₂
  let jH₁ := constantBaseChangeOpen k H c₁ j₁
  let jH₂ := constantBaseChangeOpen k H c₂ j₂
  let KH₁ := WH₁.left.functionField
  let KH₂ := WH₂.left.functionField
  let : Algebra H KH₁ := (baseToFunctionField (jH₁ ≫ cH₁)).toAlgebra
  let : Algebra H KH₂ := (baseToFunctionField (jH₂ ≫ cH₂)).toAlgebra
  let presentationH₁ := constantCoverRayFieldData k κ H c₁ j₁
  let presentationH₂ := constantCoverRayFieldData k κ H c₂ j₂
  let : Algebra (RatFunc H) KH₁ := presentationH₁.rational
  let : Algebra (RatFunc H) KH₂ := presentationH₂.rational
  have := presentationH₁.tower
  have := presentationH₂.tower
  have := presentationH₁.functionField
  have := presentationH₂.functionField
  have := presentationH₁.principal
  have := presentationH₂.principal
  have := presentationH₁.curve
  have := presentationH₂.curve
  have := presentationH₁.finiteType
  have := presentationH₂.finiteType
  let mH₁ := Inertia.openSourceBoundaryModulus cH₁ jH₁
  let mH₂ := Inertia.openSourceBoundaryModulus cH₂ jH₂
  let eH := constantCoverRayRationalPlaceEquiv k κ H c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    hr hthree₂ ℓ (ringChar k) hℓ hℓp
  let sourceTowerH₁ := constantCoverSourceTower k κ F H hFH c₁ j₁
  let sourceTowerH₂ := constantCoverSourceTower k κ F H hFH c₂ j₂
  let : Algebra F H := sourceTowerH₁.constants
  let := sourceTowerH₁.functionFields
  let := sourceTowerH₁.smallerConstants
  have := sourceTowerH₁.coefficientTower
  have := sourceTowerH₁.functionFieldTower
  have := sourceTowerH₁.finiteFunctionFields
  have := sourceTowerH₁.separableFunctionFields
  have : IsScalarTower k F H := sourceTowerH₁.baseTower
  have : FiniteDimensional F H := sourceTowerH₁.finiteConstants
  let u := constantCoverGeometricPlaceRestrict k κ H c₁ j₁ W
  have hur : (u.forgetConstants (K := F)).restrict KF₁ = w :=
    Place.ext (constantCoverGeometricPlaceRestrict_inclusion k κ F c₁ j₁ H hFH W)
  have hgenH : Algebra.adjoin KF₁ (Set.range (algebraMap H KH₁)) = ⊤ :=
    sourceTowerH₁.generatesFunctionField
  have hurat : u.IsRational :=
    Place.isRational_of_constantExtension_degree_dvd hgenH u (by
      rw [hur, w.isRational_iff_deg_eq_one.mp hrat]
      exact one_dvd _)
  have hmodH := constantCoverSourceTower_boundaryModulus_apply k κ F H hFH c₁ j₁ u
  have hu : mH₁ u = 0 := hmodH.trans ((congrArg n₁ hur).trans hw)
  let uI : {P : Place H KH₁ // mH₁ P = 0 ∧ P.deg = 1} :=
    ⟨u, hu, u.isRational_iff_deg_eq_one.mp hurat⟩
  have hVH := nativeConstantRationalPlace_matches_geometric_of_le k κ c₁ c₂ j₁ j₂
    sigma ℓ hℓ hℓp hr hthree₂ Φ hΦ v D ε hNative H hDH W hu hurat
  have hrestrict := constantCoverRayRationalPlaceEquiv_restrict
    k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ H hFH
    hr hthree₂ ℓ (ringChar k) hℓ hℓp uI wT hur
  have h := constantCoverGeometricPlaceRestrict_inclusion k κ F c₂ j₂ H hFH (v W)
  have hmove := congrArg sourceTowerH₂.restrictPlace hVH
  exact (Place.ext h).symm.trans (hmove.trans hrestrict)

/-- The marked ray map at a finite constant stage maps a rational interior Frobenius
to the Frobenius of the restriction of the corresponding geometric place. -/
@[expose] def NativeRationalRayFrobenius
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (F : IntermediateField k κ) [FiniteDimensional k F] : Prop :=
  have _ : Finite F := Module.finite_of_finite k
  have _ : IsAlgClosure F κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  have _ : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
  have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
    constantField_specMap_isFiniteEtale k F
  let WF₁ := CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))
    (originalConstantFieldCover k F)
  let WF₂ := CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))
    (originalConstantFieldCover k F)
  let cF₁ := constantBaseChangeCompactificationStructure k F c₁
  let cF₂ := constantBaseChangeCompactificationStructure k F c₂
  let jF₁ := constantBaseChangeOpen k F c₁ j₁
  let jF₂ := constantBaseChangeOpen k F c₂ j₂
  let KF₁ := WF₁.left.functionField
  let KF₂ := WF₂.left.functionField
  let _ : Algebra F KF₁ := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
  let _ : Algebra F KF₂ := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
  let presentationF₁ := constantCoverRayFieldData k κ F c₁ j₁
  let presentationF₂ := constantCoverRayFieldData k κ F c₂ j₂
  let _ : Algebra (RatFunc F) KF₁ := presentationF₁.rational
  let _ : Algebra (RatFunc F) KF₂ := presentationF₂.rational
  have _ := presentationF₁.tower
  have _ := presentationF₂.tower
  have _ := presentationF₁.functionField
  have _ := presentationF₂.functionField
  have _ := presentationF₁.principal
  have _ := presentationF₂.principal
  have _ := presentationF₁.curve
  have _ := presentationF₂.curve
  have _ := presentationF₁.finiteType
  have _ := presentationF₂.finiteType
  let n₁ := Inertia.openSourceBoundaryModulus cF₁ jF₁
  let n₂ := Inertia.openSourceBoundaryModulus cF₂ jF₂
  let ρF := constantCoverRayEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  ∀ W : Place κ (Y₁).functionField,
    let w := constantCoverGeometricPlaceRestrict k κ F c₁ j₁ W
    ∀ (hw : n₁ w = 0) (_ : w.IsRational),
      ∃ (z : Place F KF₂) (hz : n₂ z = 0),
        ρF (arithmeticRayFrobenius n₁ w hw) = arithmeticRayFrobenius n₂ z hz ∧
        constantCoverGeometricPlaceRestrict k κ F c₂ j₂ (v W) = z

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- The cofinal semilocal comparison supplies the rational Frobenius comparison
at every finite stage, including stages below its field of definition. -/
private theorem nativeRationalRayFrobenius_of_semilocal
    (sigma : Set ℕ) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ ringChar k)
    (hr : 3 ≤ Nat.card B₁) (hthree₂ : 3 ≤ Nat.card B₂)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (D : IntermediateField k κ) [FiniteDimensional k D] :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∀ (ε : semilocalUnits D₁ ≃* semilocalUnits D₂),
      NativeGeometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v ε D →
      ∀ (F : IntermediateField k κ) [FiniteDimensional k F],
        NativeRationalRayFrobenius k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v F := by
  intro originalCoefficient₁ originalCoefficient₂ D₁ D₂ ε hNative F finiteF
  unfold NativeRationalRayFrobenius
  intro finiteCardF closureF separableF etaleF WF₁ WF₂ cF₁ cF₂ jF₁ jF₂ KF₁ KF₂
    coefficientF₁ coefficientF₂ presentationF₁ presentationF₂
    rationalF₁ rationalF₂ towerF₁ towerF₂ functionFieldF₁ functionFieldF₂
    principalF₁ principalF₂ curveF₁ curveF₂ finiteTypeF₁ finiteTypeF₂ n₁ n₂ ρF W w hw hrat
  let eF := constantCoverRayRationalPlaceEquiv k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    hr hthree₂ ℓ (ringChar k) hℓ hℓp
  let wT : {P : Place F KF₁ // n₁ P = 0 ∧ P.deg = 1} :=
    ⟨w, hw, w.isRational_iff_deg_eq_one.mp hrat⟩
  refine ⟨(eF wT).val, (eF wT).property.1, ?_, ?_⟩
  · exact (constantCoverRayRationalPlaceEquiv_frobenius
      k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
      hr hthree₂ ℓ (ringChar k) hℓ hℓp wT).symm
  · exact nativeConstantRationalPlace_matches_geometric k κ c₁ c₂ j₁ j₂
      sigma ℓ hℓ hℓp hr hthree₂ Φ hΦ v D ε hNative F W hw hrat

/-- Ray Frobenius is unchanged when the interior place is identified by equality. -/
private theorem nativeRayFrobenius_congr
    {E K : Type*} [Field E] [Field K] [Finite E] [Algebra E K] [Algebra (RatFunc E) K]
    [IsScalarTower E (RatFunc E) K] [FunctionField E K] [HasPrincipalDivisors E K]
    (m : FunctionField.RayClass.Modulus E K) {v w : Place E K}
    (hv : m v = 0) (hw : m w = 0) (h : v = w) :
    arithmeticRayFrobenius m v hv = arithmeticRayFrobenius m w hw := by
  subst w
  rfl

/-- The interior Frobenius values determine a map between native ray quotients.
The target uses the quotient topology and its canonical commutative group. -/
theorem nativeRayHom_ext_of_arithmeticFrobenius
    {E K L : Type*} [Field E] [Finite E] [Field K] [Field L] [Algebra E K] [Algebra E L]
    [Algebra (RatFunc E) K] [IsScalarTower E (RatFunc E) K] [FunctionField E K]
    [HasPrincipalDivisors E K]
    [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
    [HasPrincipalDivisors E L]
    (m : FunctionField.RayClass.Modulus E K) (n : FunctionField.RayClass.Modulus E L)
    (f g : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →ₜ*
      (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n))
    (h : ∀ (P : Place E K) (hP : m P = 0),
      f (arithmeticRayFrobenius m P hP) = g (arithmeticRayFrobenius m P hP)) : f = g := by
  let target := localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n
  let targetGroup : CommGroup target :=
    @QuotientGroup.Quotient.commGroup (localAbsoluteAbelianProfinite L)
      (localAbsoluteAbelianProfiniteCommGroup L) (artinRaySubgroup n)
  have targetTopologicalGroup : @IsTopologicalGroup target inferInstance targetGroup.toGroup :=
    QuotientGroup.instIsTopologicalGroup (artinRaySubgroup n)
  have : IsClosed (artinRaySubgroup n : Set (localAbsoluteAbelianProfinite L)) :=
    isClosed_artinRaySubgroup n
  have targetHausdorff : T2Space target := by
    change T2Space (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n)
    infer_instance
  exact @rayAbelianHom_ext_arithmeticFrobenius E K _ _ _ _ _ _ _ _ target targetGroup
    inferInstance targetTopologicalGroup targetHausdorff m f g h

private def NativeConstantRayFrobeniusComparison
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (E : IntermediateField k κ) [FiniteDimensional k E] : Prop :=
  have _ : Finite E := Module.finite_of_finite k
  have _ : IsAlgClosure E κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have _ : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let WE₁ := CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))
    (originalConstantFieldCover k E)
  let WE₂ := CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))
    (originalConstantFieldCover k E)
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let _ : Algebra E WE₁.left.functionField :=
    (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let _ : Algebra E WE₂.left.functionField :=
    (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let presentationE₁ := constantCoverRayFieldData k κ E c₁ j₁
  let presentationE₂ := constantCoverRayFieldData k κ E c₂ j₂
  let _ : Algebra (RatFunc E) WE₁.left.functionField := presentationE₁.rational
  let _ : Algebra (RatFunc E) WE₂.left.functionField := presentationE₂.rational
  have _ := presentationE₁.tower
  have _ := presentationE₂.tower
  have _ := presentationE₁.functionField
  have _ := presentationE₂.functionField
  have _ := presentationE₁.principal
  have _ := presentationE₂.principal
  have _ := presentationE₁.curve
  have _ := presentationE₂.curve
  have _ := presentationE₁.finiteType
  have _ := presentationE₂.finiteType
  let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  let ρ := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  ∀ (vE : Place E WE₁.left.functionField ≃ Place E WE₂.left.functionField)
    (_ : ∀ P, (vE P).deg = P.deg)
    (_ : ∀ W, vE (constantCoverGeometricPlaceRestrict k κ E c₁ j₁ W) =
      constantCoverGeometricPlaceRestrict k κ E c₂ j₂ (v W))
    (hmodE : ∀ P, m₂ (vE P) = m₁ P)
    (P : Place E WE₁.left.functionField) (hP : m₁ P = 0),
    ρ (arithmeticRayFrobenius m₁ P hP) =
      arithmeticRayFrobenius m₂ (vE P) ((hmodE P).trans hP)

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- Recover the closed-point Frobenius at a fixed finite stage by taking
the norm from a rational place of exactly its residue degree. -/
private theorem nativeConstantRayFrobenius_of_rational
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (hRational : ∀ (F : IntermediateField k κ) [FiniteDimensional k F],
      NativeRationalRayFrobenius k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v F)
    (E : IntermediateField k κ) [FiniteDimensional k E] :
    NativeConstantRayFrobeniusComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v E := by
  unfold NativeConstantRayFrobeniusComparison
  intro finiteCardE closureE separableE etaleE WE₁ WE₂ cE₁ cE₂ jE₁ jE₂ coefficient₁ coefficient₂
    presentationE₁ presentationE₂ rational₁ rational₂ tower₁ tower₂ functionField₁ functionField₂
    principal₁ principal₂ curve₁ curve₂ finiteType₁ finiteType₂ m₁ m₂ ρ
    vE hdegE hrestrictE hmodE P hP
  classical
  have : Module.Finite E P.ResidueField := IsCurveOver.finite_residueField P
  have : NeZero P.deg := ⟨(Module.finrank_pos (R := E) (M := P.ResidueField)).ne'⟩
  obtain ⟨F, hF, hEF, hdegree⟩ :=
    FunctionField.exists_finiteConstantExtension_of_degree k κ E P.deg
  have : FiniteDimensional k F := hF
  have : Finite F := Module.finite_of_finite k
  have : IsAlgClosure F κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  have : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
    constantField_specMap_isFiniteEtale k F
  let WF₁ := CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))
    (originalConstantFieldCover k F)
  let WF₂ := CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))
    (originalConstantFieldCover k F)
  let cF₁ := constantBaseChangeCompactificationStructure k F c₁
  let cF₂ := constantBaseChangeCompactificationStructure k F c₂
  let jF₁ := constantBaseChangeOpen k F c₁ j₁
  let jF₂ := constantBaseChangeOpen k F c₂ j₂
  let KF₁ := WF₁.left.functionField
  let KF₂ := WF₂.left.functionField
  let : Algebra F KF₁ := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
  let : Algebra F KF₂ := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
  let presentationF₁ := constantCoverRayFieldData k κ F c₁ j₁
  let presentationF₂ := constantCoverRayFieldData k κ F c₂ j₂
  let : Algebra (RatFunc F) KF₁ := presentationF₁.rational
  let : Algebra (RatFunc F) KF₂ := presentationF₂.rational
  have := presentationF₁.tower
  have := presentationF₂.tower
  have := presentationF₁.functionField
  have := presentationF₂.functionField
  have := presentationF₁.principal
  have := presentationF₂.principal
  have := presentationF₁.curve
  have := presentationF₂.curve
  have := presentationF₁.finiteType
  have := presentationF₂.finiteType
  let n₁ := Inertia.openSourceBoundaryModulus cF₁ jF₁
  let n₂ := Inertia.openSourceBoundaryModulus cF₂ jF₂
  let sourceTower₁ := constantCoverSourceTower k κ E F hEF c₁ j₁
  let sourceTower₂ := constantCoverSourceTower k κ E F hEF c₂ j₂
  let : Algebra E F := sourceTower₁.constants
  have : IsScalarTower k E F := sourceTower₁.baseTower
  have : FiniteDimensional E F := sourceTower₁.finiteConstants
  obtain ⟨W, hW, _⟩ := constantCoverGeometricPlaceRestrict_fiber k κ E c₁ j₁ P
  let w := constantCoverGeometricPlaceRestrict k κ F c₁ j₁ W
  have hwr : sourceTower₁.restrictPlace w = P :=
    Place.ext ((constantCoverGeometricPlaceRestrict_inclusion
      k κ E c₁ j₁ F hEF W).trans (congrArg Place.toValuationSubring hW))
  have hmod₁ := constantCoverSourceTower_boundaryModulus_apply k κ E F hEF c₁ j₁ w
  have hw : n₁ w = 0 := hmod₁.trans ((congrArg m₁ hwr).trans hP)
  have hdegree₁ : Module.finrank E F = (sourceTower₁.restrictPlace w).deg :=
    hdegree.trans (congrArg Place.deg hwr).symm
  obtain ⟨hrat, hnorm₁⟩ :=
    constantCoverRayNorm_arithmeticFrobenius_of_degree_eq
      k κ E F hEF c₁ j₁ Ω₁ w hw hdegree₁
  obtain ⟨z, hz, hfrobF, hzw⟩ := hRational F W hw hrat
  have hzr₀ :
      sourceTower₂.restrictPlace (constantCoverGeometricPlaceRestrict k κ F c₂ j₂ (v W)) =
      constantCoverGeometricPlaceRestrict k κ E c₂ j₂ (v W) :=
    Place.ext (constantCoverGeometricPlaceRestrict_inclusion k κ E c₂ j₂ F hEF (v W))
  have hzr : sourceTower₂.restrictPlace z = vE P :=
    (congrArg sourceTower₂.restrictPlace hzw).symm.trans
      (hzr₀.trans ((hrestrictE W).symm.trans (congrArg (fun p => vE p) hW)))
  have hdegree₂ : Module.finrank E F = (sourceTower₂.restrictPlace z).deg :=
    hdegree.trans ((hdegE P).symm.trans (congrArg Place.deg hzr).symm)
  have hnorm₂ := (constantCoverRayNorm_arithmeticFrobenius_of_degree_eq
    k κ E F hEF c₂ j₂ Ω₂ z hz hdegree₂).2
  have hsource := nativeRayFrobenius_congr m₁ ((congrArg m₁ hwr).trans hP) hP hwr
  have hz₀ := (congrArg m₂ hzr).trans ((hmodE P).trans hP)
  have htarget := nativeRayFrobenius_congr m₂ hz₀ ((hmodE P).trans hP) hzr
  have hnormSource := congrArg (fun a => ρ a) (hnorm₁.trans hsource).symm
  have hnormTarget := hnorm₂.trans htarget
  have hsquare := constantCoverRayEquivOfMarked_norm k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    F hEF (arithmeticRayFrobenius n₁ w hw)
  have hupper := congrArg (fun a => constantCoverRayNorm k κ E c₂ j₂ Ω₂ F hEF a) hfrobF
  exact hnormSource.trans (hsquare.trans (hupper.trans hnormTarget))

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- Descend the geometric field map once and compare its ray maps at all
finite constant stages by rational Frobenius and the degree-matched norm. -/
theorem nativeConstantCoverRayRealization_of_rational
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (hRational : ∀ (F : IntermediateField k κ) [FiniteDimensional k F],
      NativeRationalRayFrobenius k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v F)
    (hcoeff : ∀ a : κ, ψ (algebraMap κ (Y₁).functionField a) =
      algebraMap κ (Y₂).functionField (σ a))
    (hcommute : ∀ (γ : Gal(κ/k)) (z : (Y₁).functionField),
      ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
        coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z))
    (hcomap : ∀ W, (v W).toValuationSubring = W.toValuationSubring.comap ψ.symm.toRingHom) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    (∀ W : Place κ (Y₁).functionField, W ∈ D₁ ↔ v W ∈ D₂) →
    ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
      NativeConstantCoverRayRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ σ ψ v E := by
  intro originalCoefficient₁ originalCoefficient₂ D₁ D₂ hboundary
  classical
  obtain ⟨ψ₀, hψ₀, _⟩ := existsUnique_original_fieldEquiv_of_coefficientAction
    k κ c₁ c₂ j₁ j₂ ψ hcommute
  have hdesc := exists_constantCover_fieldEquiv_of_original
    k κ c₁ c₂ j₁ j₂ σ ψ hcoeff ψ₀ (fun z => (hψ₀ z).symm)
  intro E finiteE
  unfold NativeConstantCoverRayRealization
  intro finiteCardE closureE separableE etaleE
    WE₁ WE₂ cE₁ cE₂ jE₁ jE₂ coefficient₁ coefficient₂ presentationE₁ presentationE₂
    rational₁ rational₂ tower₁ tower₂ functionField₁ functionField₂ principal₁ principal₂
    curve₁ curve₂ finiteType₁ finiteType₂ m₁ m₂ ρ
  obtain ⟨σE, hσE, e, ⟨he, hcoeffE⟩, _⟩ := hdesc E
  obtain ⟨vE, hcomapE, hordE, hdegE, hrestrictE, _⟩ :=
    exists_constantCover_openSchemeIso_of_geometric_fieldEquiv
      k κ c₁ c₂ j₁ j₂ E ψ v hcomap hboundary σE e he hcoeffE
  have hboundaryE (P : Place E WE₁.left.functionField) :
      P ∈ Inertia.openSourceBoundaryPlaces cE₁ jE₁ ↔
        vE P ∈ Inertia.openSourceBoundaryPlaces cE₂ jE₂ := by
    obtain ⟨W, hW, _⟩ := constantCoverGeometricPlaceRestrict_fiber k κ E c₁ j₁ P
    rw [← hW, hrestrictE]
    rw [TameGenericMarking.constantCoverGeometricPlaceRestrict_boundary_iff
      k κ E c₁ j₁ (tameCuspMarking k κ c₁ j₁).toTameGenericMarking,
      TameGenericMarking.constantCoverGeometricPlaceRestrict_boundary_iff
        k κ E c₂ j₂ (tameCuspMarking k κ c₂ j₂).toTameGenericMarking]
    exact hboundary W
  have hmodE (P : Place E WE₁.left.functionField) : m₂ (vE P) = m₁ P := by
    by_cases hP : P ∈ Inertia.openSourceBoundaryPlaces cE₁ jE₁
    · have hQ := (hboundaryE P).mp hP
      rw [Inertia.openSourceBoundaryModulus_apply,
        Inertia.openSourceBoundaryModulus_apply, ite_eq_left hQ, ite_eq_left hP]
    · have hQ : vE P ∉ Inertia.openSourceBoundaryPlaces cE₂ jE₂ :=
        fun h => hP ((hboundaryE P).mpr h)
      rw [Inertia.openSourceBoundaryModulus_apply,
        Inertia.openSourceBoundaryModulus_apply, ite_eq_right hQ, ite_eq_right hP]
  have hfrobE := nativeConstantRayFrobenius_of_rational k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ v hRational E vE hdegE hrestrictE hmodE
  refine ⟨σE, e, vE, hσE, he, hcoeffE, hcomapE, hordE, hdegE,
    hrestrictE, hmodE, hfrobE, ?_⟩
  intro a ha z
  obtain ⟨ρψ, hρψ, _⟩ := existsUnique_nativeRayHom_of_finiteConstant_fieldEquiv
    e vE hcomapE m₁ m₂ (Inertia.openSourceBoundaryModulus_le_one cE₁ jE₁)
      (Inertia.openSourceBoundaryModulus_le_one cE₂ jE₂) hmodE a ha
  have heq := nativeRayHom_ext_of_arithmeticFrobenius m₁ m₂
    (ContinuousMonoidHom.ofClass ρ) ρψ
    (fun P hP => (hfrobE P hP).trans (hρψ.2 P hP).symm)
  exact (DFunLike.congr_fun heq (QuotientGroup.mk' (artinRaySubgroup m₁) z)).trans
    (hρψ.1 z)

/-- The same reconstructed field map realizes the original native ray
quotients at every finite constant stage. Descent uses the actual Frobenius
fixed field. Rational-point transfer compares each stage with a common
larger stage; degree-matched norm then preserves every closed Frobenius
without cancelling a power in a torsion group. -/
theorem exists_original_nativeRayRealization_of_marked
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let _ : MulAction Gal(κ/k) B₁ := geometricBoundaryAction k κ c₁ j₁
    let _ : MulAction Gal(κ/k) B₂ := geometricBoundaryAction k κ c₂ j₂
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∃ (τ : B₁ ≃ B₂) (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
      (ε : semilocalUnits D₁ ≃* semilocalUnits D₂) (σ : κ ≃+* κ)
      (ψ : (Y₁).functionField ≃+* (Y₂).functionField),
      (∀ (γ : Gal(κ/k)) s, τ (γ • s) = γ • τ s) ∧
      (∀ s, v (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val =
        (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ s)).val) ∧
      (∀ a : κ, ψ (algebraMap κ (Y₁).functionField a) =
        algebraMap κ (Y₂).functionField (σ a)) ∧
      (∀ (γ : Gal(κ/k)) (z : (Y₁).functionField),
        ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
          coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z)) ∧
      (∀ W, (v W).toValuationSubring = W.toValuationSubring.comap ψ.symm.toRingHom) ∧
      (∀ W f, (v W).ord (ψ f) = W.ord f) ∧
      (∀ a : semilocalUnits D₁, ψ (a.val : (Y₁).functionField) =
        ((ε a).val : (Y₂).functionField)) ∧
      (let M₁ := originalGeometricOpenPairModel k κ c₁ j₁
       let M₂ := originalGeometricOpenPairModel k κ c₂ j₂
       let jbar₁ := coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
       let jbar₂ := coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
       ∃ t : M₁.C ≅ M₂.C,
         (t.hom ≫ M₂.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = M₁.toBase) ∧
         (∀ (hdense : DenseRange t.hom) z,
           t.hom.denseFieldMap hdense (M₂.ffEquiv z) = M₁.ffEquiv (ψ.symm z)) ∧
         (∀ x : closedPoints M₁.C,
           t.hom x.val = (M₂.placeEquiv.symm (v (M₁.placeOfPoint x))).val) ∧
         ∃ f : (Y₁) ≅ (Y₂),
           f.hom ≫ jbar₂ = jbar₁ ≫ t.hom ∧
           f.hom ≫ (jbar₂ ≫ M₂.toBase) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) =
             jbar₁ ≫ M₁.toBase) ∧
      ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
        NativeConstantCoverRayRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ σ ψ v E := by
  intro originalCoefficient₁ originalCoefficient₂ action₁ action₂ D₁ D₂
  classical
  obtain ⟨τ, v, ε, σ, ψ, hτ, hcusp, hcoeff, hcommute, hcomap, hord, hunit, hgeo, D, hD, hNative⟩ :=
    exists_original_geometric_fieldEquiv_of_marked k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  have : FiniteDimensional k D := hD
  have hthree₂ : 3 ≤ Nat.card B₂ := (Nat.card_congr τ) ▸ hr
  obtain ⟨ℓ, hℓ, hℓprime, hℓunit⟩ := hprime
  have : Fact ℓ.Prime := ⟨hℓprime⟩
  have hℓp : ℓ ≠ ringChar k := by
    intro h
    apply hℓunit.ne_zero
    exact (congrArg (fun n : ℕ => (n : k)) h).trans (CharP.cast_eq_zero k (ringChar k))
  let b₁ := originalGeometricBoundaryEquiv k κ c₁ j₁
  let b₂ := originalGeometricBoundaryEquiv k κ c₂ j₂
  have hboundary (W : Place κ (Y₁).functionField) : W ∈ D₁ ↔ v W ∈ D₂ := by
    constructor
    · intro hW
      obtain ⟨s, hs⟩ := b₁.surjective ⟨W, hW⟩
      have hs' : (b₁ s).val = W := congrArg Subtype.val hs
      have hv : v W = (b₂ (τ s)).val := (congrArg v hs').symm.trans (hcusp s)
      rw [hv]
      exact (b₂ (τ s)).property
    · intro hW
      obtain ⟨s, hs⟩ := b₂.surjective ⟨v W, hW⟩
      have hs' : (b₂ s).val = v W := congrArg Subtype.val hs
      have hv : v (b₁ (τ.symm s)).val = v W :=
        (hcusp (τ.symm s)).trans
          ((congrArg (fun t => (b₂ t).val) (τ.apply_symm_apply s)).trans hs')
      exact v.injective hv ▸ (b₁ (τ.symm s)).property
  refine ⟨τ, v, ε, σ, ψ, hτ, hcusp, hcoeff, hcommute, hcomap, hord, hunit, hgeo,
    ?_⟩
  have hRational := nativeRationalRayFrobenius_of_semilocal k κ c₁ c₂ j₁ j₂
    sigma ℓ hℓ hℓp hr hthree₂ Φ hΦ v D ε hNative
  exact nativeConstantCoverRayRealization_of_rational k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ σ ψ v hRational hcoeff hcommute hcomap hboundary

end OriginalNativeCuspRayUnits

end EtaleFundamentalGroups.Tame
