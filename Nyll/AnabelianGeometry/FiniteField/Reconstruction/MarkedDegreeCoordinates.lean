/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.FirstRayReconstruction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GenericFirstRayReconstruction
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverSourceRayGroups
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceArithmeticDegree
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.FirstQuotientKernelRelabel
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Basic.FunLike.Basic
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation

/-!
# Canonical-source marked degree coordinates

The proved equality of the original arithmetic kernels relabels the same
first quotient in any common scheme universe. The comparison preserves
original representatives, arithmetic degree and abelianization.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory TopologicalSpace
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open LocalClassFieldTheory ClassFormation

namespace AnabelianGeometry.FiniteField

attribute [local instance]
  normalizationCommAlgGaloisAction
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

private theorem markedArithmeticFirstEquiv_eq_kernelRelabel_of_mk
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    {D E : Subgroup P} [D.Normal] [E.Normal]
    (h : D = E) (e : ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient E)
    (he : ∀ g : P, e (arithmeticFirstMk D g) = arithmeticFirstMk E g) :
    e = arithmeticFirstKernelRelabel h := by
  apply DFunLike.ext e (arithmeticFirstKernelRelabel h)
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel D) x
  exact (he g).trans (arithmeticFirstKernelRelabel_apply_mk h g).symm

variable (k κ : Type u) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "d₁" => genericFirstSourceArithmeticDegree k F₁ (j₁ ≫ c₁) p₁
local notation "d₂" => genericFirstSourceArithmeticDegree k F₂ (j₂ ≫ c₂) p₂
local notation "v₁" => openSourcePlaceEquiv c₁ j₁
local notation "v₂" => openSourcePlaceEquiv c₂ j₂
local notation "m₁" => openSourceBoundaryModulus c₁ j₁
local notation "m₂" => openSourceBoundaryModulus c₂ j₂
local notation "ι₁" => canonicalSourceDegreeFirstEquiv k κ (j₁ ≫ c₁)
local notation "ι₂" => canonicalSourceDegreeFirstEquiv k κ (j₂ ≫ c₂)
local notation "hker₁" =>
  (Eq.symm (canonicalSourceArithmeticDegree_ker_commonClosure k κ (j₁ ≫ c₁)))
local notation "hker₂" =>
  (Eq.symm (canonicalSourceArithmeticDegree_ker_commonClosure k κ (j₂ ≫ c₂)))

variable
  (e : ArithmeticQuotient sigma (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
      (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
      (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
      (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))) (e x) =
    arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
      (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))) x)

local notation "eκ" => firstEquivOfMarked sigma π₁ π₂ e he

/-- The same original first map in native degree coordinates. The
coordinate change is induced solely by the proved kernel equalities. -/
def markedDegreeFirstEquivOfSigma :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ArithmeticFirstQuotient (d₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (d₂).toMonoidHom.ker := by
  intro firstBaseAlgebra secondBaseAlgebra
  have normalπ₁ : (π₁).toMonoidHom.ker.Normal := MonoidHom.normal_ker (π₁).toMonoidHom
  have normalπ₂ : (π₂).toMonoidHom.ker.Normal := MonoidHom.normal_ker (π₂).toMonoidHom
  have normald₁ : (d₁).toMonoidHom.ker.Normal := MonoidHom.normal_ker (d₁).toMonoidHom
  have normald₂ : (d₂).toMonoidHom.ker.Normal := MonoidHom.normal_ker (d₂).toMonoidHom
  exact @arithmeticFirstEquivRelabel
    π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂)
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    (π₁).toMonoidHom.ker (d₁).toMonoidHom.ker normalπ₁ normald₁
    (π₂).toMonoidHom.ker (d₂).toMonoidHom.ker normalπ₂ normald₂
    hker₁ hker₂ eκ

local notation "eD" => markedDegreeFirstEquivOfSigma k κ c₁ c₂ j₁ j₂ sigma e he

omit [IsSepClosed κ] [AlgebraicGeometry.IsIntegral C₁] [IsNormalIntegral C₁]
    [AlgebraicGeometry.IsIntegral C₂] [IsNormalIntegral C₂] [IsAffine U₁] [IsAffine U₂]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁] [IsProper c₂]
    [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂] [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)] in
/-- The native first map retains the actual mixed-quotient representative. -/
theorem markedDegreeFirstEquivOfSigma_firstProjection :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (g : ArithmeticQuotient sigma (π₁).toMonoidHom.ker),
    eD (ι₁ (firstProjection (π₁).toMonoidHom.ker sigma g)) =
      ι₂ (firstProjection (π₂).toMonoidHom.ker sigma (e g)) := by
  intro firstBaseAlgebra secondBaseAlgebra g
  have normalπ₁ : (π₁).toMonoidHom.ker.Normal := MonoidHom.normal_ker (π₁).toMonoidHom
  have normalπ₂ : (π₂).toMonoidHom.ker.Normal := MonoidHom.normal_ker (π₂).toMonoidHom
  have normald₁ : (d₁).toMonoidHom.ker.Normal := MonoidHom.normal_ker (d₁).toMonoidHom
  have normald₂ : (d₂).toMonoidHom.ker.Normal := MonoidHom.normal_ker (d₂).toMonoidHom
  have hι₁ : ι₁ = @arithmeticFirstKernelRelabel
      π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) inferInstance inferInstance inferInstance
      (π₁).toMonoidHom.ker (d₁).toMonoidHom.ker normalπ₁ normald₁ hker₁ :=
    @markedArithmeticFirstEquiv_eq_kernelRelabel_of_mk
      π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) inferInstance inferInstance inferInstance
      (π₁).toMonoidHom.ker (d₁).toMonoidHom.ker normalπ₁ normald₁ hker₁ ι₁
      (fun a => canonicalSourceDegreeFirstEquiv_apply_mk k κ (j₁ ≫ c₁) a)
  have hι₂ : ι₂ = @arithmeticFirstKernelRelabel
      π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) inferInstance inferInstance inferInstance
      (π₂).toMonoidHom.ker (d₂).toMonoidHom.ker normalπ₂ normald₂ hker₂ :=
    @markedArithmeticFirstEquiv_eq_kernelRelabel_of_mk
      π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) inferInstance inferInstance inferInstance
      (π₂).toMonoidHom.ker (d₂).toMonoidHom.ker normalπ₂ normald₂ hker₂ ι₂
      (fun a => canonicalSourceDegreeFirstEquiv_apply_mk k κ (j₂ ≫ c₂) a)
  have relabelCoordinate := @arithmeticFirstEquivRelabel_apply
    π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂)
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    (π₁).toMonoidHom.ker (d₁).toMonoidHom.ker normalπ₁ normald₁
    (π₂).toMonoidHom.ker (d₂).toMonoidHom.ker normalπ₂ normald₂
    hker₁ hker₂ eκ (firstProjection (π₁).toMonoidHom.ker sigma g)
  have markedRepresentative := firstEquivOfMarked_firstProjection sigma π₁ π₂ e he g
  exact (congrArg eD (DFunLike.congr_fun hι₁ _)).trans
    (relabelCoordinate.trans ((DFunLike.congr_fun hι₂ _).symm.trans
      (congrArg ι₂ markedRepresentative)))

omit [IsSepClosed κ] [AlgebraicGeometry.IsIntegral C₁] [IsNormalIntegral C₁]
    [AlgebraicGeometry.IsIntegral C₂] [IsNormalIntegral C₂] [IsAffine U₁] [IsAffine U₂]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁] [IsProper c₂]
    [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂] [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)] in
/-- The same marked mixed map preserves the native Frobenius-degree label. -/
theorem markedDegreeFirstEquivOfSigma_over_base :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (g : ArithmeticFirstQuotient (d₁).toMonoidHom.ker),
    arithmeticFirstProjection d₂ (eD g) = arithmeticFirstProjection d₁ g := by
  intro firstBaseAlgebra secondBaseAlgebra g
  obtain ⟨a, rfl⟩ := (ι₁).surjective g
  have normalπ₁ : (π₁).toMonoidHom.ker.Normal := MonoidHom.normal_ker (π₁).toMonoidHom
  have normalπ₂ : (π₂).toMonoidHom.ker.Normal := MonoidHom.normal_ker (π₂).toMonoidHom
  have normald₁ : (d₁).toMonoidHom.ker.Normal := MonoidHom.normal_ker (d₁).toMonoidHom
  have normald₂ : (d₂).toMonoidHom.ker.Normal := MonoidHom.normal_ker (d₂).toMonoidHom
  have hι₁ : ι₁ = @arithmeticFirstKernelRelabel
      π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) inferInstance inferInstance inferInstance
      (π₁).toMonoidHom.ker (d₁).toMonoidHom.ker normalπ₁ normald₁ hker₁ :=
    @markedArithmeticFirstEquiv_eq_kernelRelabel_of_mk
      π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) inferInstance inferInstance inferInstance
      (π₁).toMonoidHom.ker (d₁).toMonoidHom.ker normalπ₁ normald₁ hker₁ ι₁
      (fun a => canonicalSourceDegreeFirstEquiv_apply_mk k κ (j₁ ≫ c₁) a)
  have hι₂ : ι₂ = @arithmeticFirstKernelRelabel
      π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) inferInstance inferInstance inferInstance
      (π₂).toMonoidHom.ker (d₂).toMonoidHom.ker normalπ₂ normald₂ hker₂ :=
    @markedArithmeticFirstEquiv_eq_kernelRelabel_of_mk
      π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) inferInstance inferInstance inferInstance
      (π₂).toMonoidHom.ker (d₂).toMonoidHom.ker normalπ₂ normald₂ hker₂ ι₂
      (fun a => canonicalSourceDegreeFirstEquiv_apply_mk k κ (j₂ ≫ c₂) a)
  have relabelCoordinate := @arithmeticFirstEquivRelabel_apply
    π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂)
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    (π₁).toMonoidHom.ker (d₁).toMonoidHom.ker normalπ₁ normald₁
    (π₂).toMonoidHom.ker (d₂).toMonoidHom.ker normalπ₂ normald₂
    hker₁ hker₂ eκ a
  have heq : eD (ι₁ a) = ι₂ (eκ a) :=
    (congrArg eD (DFunLike.congr_fun hι₁ a)).trans
      (relabelCoordinate.trans (DFunLike.congr_fun hι₂ (eκ a)).symm)
  have targetDegree := canonicalSourceDegreeFirstEquiv_over_base k κ (j₂ ≫ c₂) (eκ a)
  have sourceDegree := canonicalSourceDegreeFirstEquiv_over_base k κ (j₁ ≫ c₁) a
  have markedBase := firstEquivOfMarked_over_base sigma π₁ π₂ e he a
  rw [markedBase] at targetDegree
  exact (congrArg (arithmeticFirstProjection d₂) heq).trans
    (targetDegree.trans sourceDegree.symm)

omit [IsSepClosed κ] [AlgebraicGeometry.IsIntegral C₁] [IsNormalIntegral C₁]
    [AlgebraicGeometry.IsIntegral C₂] [IsNormalIntegral C₂] [IsAffine U₁] [IsAffine U₂]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁] [IsProper c₂]
    [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂] [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)] in
/-- Relabeling leaves the full original arithmetic abelianized map
equal to the one extracted directly from the same marked mixed input. -/
theorem markedDegreeFirstEquivOfSigma_abelian :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    arithmeticAbelianEquivOfFirst (d₁).toMonoidHom.ker (d₂).toMonoidHom.ker eD =
      arithmeticAbelianEquivOfMarked sigma π₁ π₂ e he := by
  intro firstBaseAlgebra secondBaseAlgebra
  have normalπ₁ : (π₁).toMonoidHom.ker.Normal := MonoidHom.normal_ker (π₁).toMonoidHom
  have normalπ₂ : (π₂).toMonoidHom.ker.Normal := MonoidHom.normal_ker (π₂).toMonoidHom
  have normald₁ : (d₁).toMonoidHom.ker.Normal := MonoidHom.normal_ker (d₁).toMonoidHom
  have normald₂ : (d₂).toMonoidHom.ker.Normal := MonoidHom.normal_ker (d₂).toMonoidHom
  have compactd₁ : CompactSpace (d₁).toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker d₁
  have compactd₂ : CompactSpace (d₂).toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker d₂
  exact @arithmeticAbelianEquivOfFirst_relabel
    π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂)
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    (π₁).toMonoidHom.ker (d₁).toMonoidHom.ker normalπ₁ normald₁
    (π₂).toMonoidHom.ker (d₂).toMonoidHom.ker normalπ₂ normald₂
    hker₁ hker₂ eκ
    inferInstance inferInstance inferInstance inferInstance
    inferInstance compactd₁ inferInstance compactd₂

end AnabelianGeometry.FiniteField
