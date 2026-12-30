module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SourceTower
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRationalSupport
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalUnitsRayTransport

/-! # Compatibility of marked semilocal isomorphisms with inclusions -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section OriginalNativeCuspRayUnits

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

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

local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)

local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

local notation "x₁" => X₁.genericExtensionMorphism Ω₁

local notation "x₂" => X₂.genericExtensionMorphism Ω₂

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

open scoped BigOperators

/-- The two semilocal comparisons commute with the given maps of function fields. -/
@[expose] def RationalSupportSemilocalInclusionAt
    {E F KE₁ KE₂ KF₁ KF₂ : Type} [Field E] [Finite E] [Field F] [Finite F]
    [Field KE₁] [Field KE₂] [Field KF₁] [Field KF₂]
    [Algebra E KE₁] [Algebra E KE₂] [Algebra F KF₁] [Algebra F KF₂]
    [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
    [FunctionField E KE₁]
    [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
    [FunctionField E KE₂]
    [Algebra (RatFunc F) KF₁] [IsScalarTower F (RatFunc F) KF₁]
    [FunctionField F KF₁]
    [Algebra (RatFunc F) KF₂] [IsScalarTower F (RatFunc F) KF₂]
    [FunctionField F KF₂]
    [Algebra.EssFiniteType E KE₁] [IsCurveOver E KE₁]
    [Algebra.EssFiniteType E KE₂] [IsCurveOver E KE₂]
    [Algebra.EssFiniteType F KF₁] [IsCurveOver F KF₁]
    [Algebra.EssFiniteType F KF₂] [IsCurveOver F KF₂]
    [Algebra KE₁ KF₁] [Algebra KE₂ KF₂]
    (m₁ : FunctionField.RayClass.Modulus E KE₁) (m₂ : FunctionField.RayClass.Modulus E KE₂)
    (n₁ : FunctionField.RayClass.Modulus F KF₁) (n₂ : FunctionField.RayClass.Modulus F KF₂)
    (ρ : (localAbsoluteAbelianProfinite KE₁ ⧸ artinRaySubgroup m₁) ≃*
      (localAbsoluteAbelianProfinite KE₂ ⧸ artinRaySubgroup m₂))
    (σ : (localAbsoluteAbelianProfinite KF₁ ⧸ artinRaySubgroup n₁) ≃*
      (localAbsoluteAbelianProfinite KF₂ ⧸ artinRaySubgroup n₂))
    {Cusp₁ Cusp₂ : Type} (τ : Cusp₁ ≃ Cusp₂)
    (vE₁ : Cusp₁ → Place E KE₁) (vE₂ : Cusp₂ → Place E KE₂)
    (vF₁ : Cusp₁ → Place F KF₁) (vF₂ : Cusp₂ → Place F KF₂) (split : Prop) : Prop :=
  let S₁ := rationalPlaceSupport E KE₁
  let T₁ := rationalPlaceSupport F KF₁
  ∀ (_hd₂ : split)
    (lower : RationalSupportPlaceMatch m₁ m₂ ρ τ vE₁ vE₂)
    (upper : RationalSupportPlaceMatch n₁ n₂ σ τ vF₁ vF₂)
    (unitsE : RationalSupportSemilocalMatch m₁ m₂ lower.equiv ρ)
    (unitsF : RationalSupportSemilocalMatch n₁ n₂ upper.equiv σ)
    (u : semilocalUnitsWithDivisorSupport m₁ S₁),
    let hasImageValue (uF : semilocalUnitsWithDivisorSupport n₁ T₁) :=
      uF.val = Units.map (algebraMap KE₁ KF₁) u.val
    let compatible (uF : semilocalUnitsWithDivisorSupport n₁ T₁) :=
      (unitsF.equiv uF).val = Units.map (algebraMap KE₂ KF₂) (unitsE.equiv u).val
    (∃ uF, hasImageValue uF ∧ compatible uF) ∧ ∀ uF, hasImageValue uF → compatible uF

/-- Compatibility of the semilocal functions with the fixed finite étale
constant-cover field maps. -/
@[expose] def NativeRationalSupportSemilocalInclusion
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    (hEF : E ≤ F) (τ : B₁ ≃ B₂) : Prop :=
  let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  have _ : Finite E := Module.finite_of_finite k
  have _ : Finite F := Module.finite_of_finite k
  have _ : IsAlgClosure E κ := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have _ : IsAlgClosure F κ := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  have _ : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have _ : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
  have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
    constantField_specMap_isFiniteEtale k F
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let cF₁ := constantBaseChangeCompactificationStructure k F c₁
  let cF₂ := constantBaseChangeCompactificationStructure k F c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let jF₁ := constantBaseChangeOpen k F c₁ j₁
  let jF₂ := constantBaseChangeOpen k F c₂ j₂
  let KE₁ := ((pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)).left.functionField
  let KE₂ := ((pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)).left.functionField
  let KF₁ := ((pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k F)).left.functionField
  let KF₂ := ((pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k F)).left.functionField
  let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let _ : Algebra F KF₁ := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
  let _ : Algebra F KF₂ := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
  let _ : SMul E (RatFunc E) := (inferInstance : Algebra E (RatFunc E)).toSMul
  let _ : SMul F (RatFunc F) := (inferInstance : Algebra F (RatFunc F)).toSMul
  ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
    [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
    [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
    [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
    [Algebra (RatFunc F) KF₁] [IsScalarTower F (RatFunc F) KF₁]
    [FunctionField F KF₁] [HasPrincipalDivisors F KF₁]
    [Algebra (RatFunc F) KF₂] [IsScalarTower F (RatFunc F) KF₂]
    [FunctionField F KF₂] [HasPrincipalDivisors F KF₂],
  have _ : IsCurveOver E KE₁ := FunctionField.isCurveOver E KE₁
  have _ : IsCurveOver E KE₂ := FunctionField.isCurveOver E KE₂
  have _ : IsCurveOver F KF₁ := FunctionField.isCurveOver F KF₁
  have _ : IsCurveOver F KF₂ := FunctionField.isCurveOver F KF₂
  have _ : Algebra.EssFiniteType E KE₁ := FunctionField.essFiniteType E KE₁
  have _ : Algebra.EssFiniteType E KE₂ := FunctionField.essFiniteType E KE₂
  have _ : Algebra.EssFiniteType F KF₁ := FunctionField.essFiniteType F KF₁
  have _ : Algebra.EssFiniteType F KF₂ := FunctionField.essFiniteType F KF₂
  let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  let n₁ := Inertia.openSourceBoundaryModulus cF₁ jF₁
  let n₂ := Inertia.openSourceBoundaryModulus cF₂ jF₂
  let vE₁ := fun s : B₁ => constantCoverGeometricPlaceRestrict k κ E c₁ j₁
    (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val
  let vE₂ := fun s : B₂ => constantCoverGeometricPlaceRestrict k κ E c₂ j₂
    (originalGeometricBoundaryEquiv k κ c₂ j₂ s).val
  let vF₁ := fun s : B₁ => constantCoverGeometricPlaceRestrict k κ F c₁ j₁
    (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val
  let vF₂ := fun s : B₂ => constantCoverGeometricPlaceRestrict k κ F c₂ j₂
    (originalGeometricBoundaryEquiv k κ c₂ j₂ s).val
  let ρ := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let σ := constantCoverRayEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let sourceTower₁ := constantCoverSourceTower k κ E F hEF c₁ j₁
  let sourceTower₂ := constantCoverSourceTower k κ E F hEF c₂ j₂
  let _ : Algebra E F := sourceTower₁.constants
  let _ : Algebra KE₁ KF₁ := sourceTower₁.functionFields
  let _ : Algebra E KF₁ := sourceTower₁.smallerConstants
  have _ : IsScalarTower E F KF₁ := sourceTower₁.coefficientTower
  have _ : IsScalarTower E KE₁ KF₁ := sourceTower₁.functionFieldTower
  have _ : FiniteDimensional KE₁ KF₁ := sourceTower₁.finiteFunctionFields
  let _ : Algebra KE₂ KF₂ := sourceTower₂.functionFields
  let _ : Algebra E KF₂ := sourceTower₂.smallerConstants
  have _ : IsScalarTower E F KF₂ := sourceTower₂.coefficientTower
  have _ : IsScalarTower E KE₂ KF₂ := sourceTower₂.functionFieldTower
  have _ : FiniteDimensional KE₂ KF₂ := sourceTower₂.finiteFunctionFields
  RationalSupportSemilocalInclusionAt m₁ m₂ n₁ n₂ ρ.toMulEquiv σ.toMulEquiv
    τ vE₁ vE₂ vF₁ vF₂ (∀ v : Place k X₂.functionField,
      v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k E)

/-- The original principal-symbol transfer in the coordinates of the fixed
finite étale source tower. -/
private theorem constantCoverSourceTower_principalArtinTransition
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ]
    [IsFiniteEtale (Spec.algebraMap k E)] [IsFiniteEtale (Spec.algebraMap k F)]
    (hEF : E ≤ F)
    {C X : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)] :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let KE := (constantBaseChangeCompactification k E (j ≫ c)).functionField
    let KF := (constantBaseChangeCompactification k F (j ≫ c)).functionField
    let cE := constantBaseChangeCompactificationStructure k E c
    let cF := constantBaseChangeCompactificationStructure k F c
    let jE := constantBaseChangeOpen k E c j
    let jF := constantBaseChangeOpen k F c j
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let cover := constantCoverSourceCover k κ E F hEF (j ≫ c)
    have _ : ConnectedSpace cover.left :=
      AnabelianGeometry.ArithmeticIsomorphisms.nestedConstantCover_connected k κ (j ≫ c) F
    have _ : CategoryTheory.PreGaloisCategory.IsConnected cover :=
      isConnected_of_connectedSpace_left cover
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra cover
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE KF := constantCoverSource_coefficientTower k κ E F hEF c j
    have _ : FiniteDimensional KE KF :=
      finiteDimensional_functionField_of_finiteEtale_isConnected cover
    let m := Inertia.openSourceBoundaryModulus cE jE
    let n := Inertia.openSourceBoundaryModulus cF jF
    let t :=
      (constantCoverRayTransfer k κ E c j (SeparableClosure X.functionField) F hEF).toMonoidHom
    RationalSupportPrincipalArtinTransition m n
      (fun w : Place F KF => (w.forgetConstants (K := E)).restrict KE) t (algebraMap KE KF) := by
  intro finiteE finiteF KE KF cE cF jE jF lower upper
    rationalE towerE functionFieldE principalE rationalF towerF functionFieldF principalF
    cover connectedSpace connectedCover constants fields ground
    coefficientTower fieldTower finiteFields m n t
  unfold RationalSupportPrincipalArtinTransition
  intro w hw a
  have native := constantCoverRayTransfer_principalLocal k κ E F hEF c j
    (SeparableClosure X.functionField) w hw a
  with_reducible exact native

omit [CompactSpace X₁] [CompactSpace X₂] in
/-- The semilocal functions recovered from the same original marked map
commute with the literal finite constant-cover field inclusions. The actual
rational-place theorem proves restriction, native Artin transfer proves the
local squares, and the original boundary bound supplies uniqueness. No
semilocal coherence or all-place correspondence is assumed. -/
theorem original_native_rationalSupportSemilocalEquiv_inclusion
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    (hEF : E ≤ F) (τ : B₁ ≃ B₂) (hr : 3 ≤ Nat.card B₁) :
    NativeRationalSupportSemilocalInclusion k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E F hEF τ := by
  unfold NativeRationalSupportSemilocalInclusion
  intro originalCoefficient₂ finiteE finiteF closureE closureF separableE separableF etaleE etaleF
    cE₁ cE₂ cF₁ cF₂ jE₁ jE₂ jF₁ jF₂ KE₁ KE₂ KF₁ KF₂
    coefficientE₁ coefficientE₂ coefficientF₁ coefficientF₂
    actionE actionF
    rationalE₁ towerE₁ functionFieldE₁ principalE₁
    rationalE₂ towerE₂ functionFieldE₂ principalE₂
    rationalF₁ towerF₁ functionFieldF₁ principalF₁
    rationalF₂ towerF₂ functionFieldF₂ principalF₂
    curveE₁ curveE₂ curveF₁ curveF₂ finiteTypeE₁ finiteTypeE₂ finiteTypeF₁ finiteTypeF₂
    m₁ m₂ n₁ n₂ vE₁ vE₂ vF₁ vF₂ ρ σ sourceTower₁ sourceTower₂ constantAlgebra
    fieldAlgebra₁ groundAlgebra₁ coefficientTower₁ fieldTower₁ finiteField₁
    fieldAlgebra₂ groundAlgebra₂ coefficientTower₂ fieldTower₂ finiteField₂
  unfold RationalSupportSemilocalInclusionAt
  intro S₁ T₁ hd₂ lower upper unitsE unitsF u hasImageValue compatible
  let e := lower.equiv
  let f := upper.equiv
  let ε := unitsE.equiv
  let η := unitsF.equiv
  have : IsScalarTower k E F := sourceTower₁.baseTower
  have : FiniteDimensional E F := sourceTower₁.finiteConstants
  have separableFields₁ : Algebra.IsSeparable KE₁ KF₁ := sourceTower₁.separableFunctionFields
  have separableFields₂ : Algebra.IsSeparable KE₂ KF₂ := sourceTower₂.separableFunctionFields
  have hgen₁ : Algebra.adjoin KE₁ (Set.range (algebraMap F KF₁)) = ⊤ :=
    sourceTower₁.generatesFunctionField
  have hgen₂ : Algebra.adjoin KE₂ (Set.range (algebraMap F KF₂)) = ⊤ :=
    sourceTower₂.generatesFunctionField
  have hmod₁ : modulusForgetConstants E F KF₁ n₁ = reindexAlongPlaces KF₁ m₁ :=
    constantCoverSourceTower_boundaryModulus k κ E F hEF c₁ j₁
  have hmod₂ : modulusForgetConstants E F KF₂ n₂ = reindexAlongPlaces KF₂ m₂ :=
    constantCoverSourceTower_boundaryModulus k κ E F hEF c₂ j₂
  have hr₂ : 3 ≤ Nat.card B₂ := (Nat.card_congr τ) ▸ hr
  have hdegree : (1 : ℤ) < ∑ P ∈ n₂.support, (P.deg : ℤ) :=
    constantCoverSource_boundaryDegree_gt_one k κ F c₂ j₂ hr₂
  have hplaces (v : S₁) (w : T₁)
      (hw : (w.val.forgetConstants (K := E)).restrict KE₁ = v.val) :
      ((f w).val.forgetConstants (K := E)).restrict KE₂ = (e v).val :=
    original_native_rationalPlaceEquiv_restrict k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E F hEF τ
      lower upper hdegree v w hw
  have hlift (v : S₁) : ∃ w : T₁, (w.val.forgetConstants (K := E)).restrict KE₁ = v.val := by
    have hv : v.val.IsRational := (v.val.isRational_iff_deg_eq_one).mpr
      ((mem_rationalPlaceSupport E KE₁ v.val).mp v.property)
    have hLift := constantCoverSourceTower_existsUnique_rationalPlace_above
      k κ E F hEF c₁ j₁ v.val hv
    obtain ⟨w, hw, hrat⟩ := hLift.exists
    exact ⟨⟨w, (mem_rationalPlaceSupport F KF₁ w).mpr
      ((w.isRational_iff_deg_eq_one).mp hrat)⟩, hw⟩
  have hgenField₂ : IntermediateField.adjoin F (Set.range (algebraMap KE₂ KF₂)) = ⊤ :=
    constantCoverSource_adjoin_constants k κ E F hEF c₂ j₂
  have restrictIff := @rationalSupportPlaceEquiv_restrict_iff E F KE₁ KE₂ KF₁ KF₂
    inferInstance finiteE inferInstance finiteF constantAlgebra
    inferInstance coefficientE₁ finiteTypeE₁ curveE₁
    inferInstance coefficientE₂ finiteTypeE₂ curveE₂
    inferInstance groundAlgebra₁ coefficientF₁ fieldAlgebra₁
    coefficientTower₁ fieldTower₁ separableFields₁ finiteTypeF₁ curveF₁
    inferInstance groundAlgebra₂ coefficientF₂ fieldAlgebra₂
    coefficientTower₂ fieldTower₂ separableFields₂ finiteTypeF₂ curveF₂
  have hplaces_iff := restrictIff hgenField₂ e f hplaces hlift
  let boundaryE := constantCoverBoundarySupport_of_degree_dvd k κ E c₂ j₂ hd₂
  have hsplit := boundaryE.degree_one
  have hdF (v : Place k X₂.functionField)
      (hv : v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂) : v.deg ∣ Module.finrank k F :=
    (hd₂ v hv).trans (IntermediateField.finrank_dvd_of_le_right hEF)
  let boundaryF := constantCoverBoundarySupport_of_degree_dvd k κ F c₂ j₂ hdF
  have hcard_eq : Nat.card B₂ = n₂.support.card :=
    (Nat.card_congr boundaryF.equiv).trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
  have hcard : 1 < n₂.support.card :=
    lt_of_lt_of_le (by decide : 1 < 3) (hcard_eq ▸ hr₂)
  let t₁ := constantCoverRayTransfer k κ E c₁ j₁ Ω₁ F hEF
  let t₂ := constantCoverRayTransfer k κ E c₂ j₂ Ω₂ F hEF
  have baseChange := rationalSupportSemilocalEquiv_baseChange
    hgen₁ hgen₂ m₁ m₂ n₁ n₂ hmod₁ hmod₂ e f ε η
    lower.zero_iff upper.zero_iff hplaces_iff hsplit hcard
    unitsE.order unitsF.order ρ.toMulEquiv σ.toMulEquiv t₁.toMonoidHom t₂.toMonoidHom
  have hmarked (a : localAbsoluteAbelianProfinite KE₁ ⧸ artinRaySubgroup m₁) :
      σ (t₁ a) = t₂ (ρ a) :=
    constantCoverRayEquivOfMarked_transfer k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ F hEF a
  have atTransfer := baseChange hmarked
  have atBoundaries := atTransfer unitsE.artin unitsF.artin
  have local₁ := constantCoverSourceTower_principalArtinTransition k κ E F hEF c₁ j₁
  have local₂ := constantCoverSourceTower_principalArtinTransition k κ E F hEF c₂ j₂
  have atFirstLocal := atBoundaries local₁
  have htransition := atFirstLocal local₂ u
  let b := rationalSupportUnitsBaseChange hgen₁ m₁ n₁ hmod₁ u
  have hb : hasImageValue b := rationalSupportUnitsBaseChange_coe hgen₁ m₁ n₁ hmod₁ u
  have hηb : compatible b := congrArg Subtype.val htransition
  refine ⟨⟨b, hb, hηb⟩, ?_⟩
  intro uF huF
  have hu : uF = b := Subtype.ext (huF.trans hb.symm)
  exact (congrArg (fun q => (η q).val) hu).trans hηb

end OriginalNativeCuspRayUnits

end EtaleFundamentalGroups.Tame
