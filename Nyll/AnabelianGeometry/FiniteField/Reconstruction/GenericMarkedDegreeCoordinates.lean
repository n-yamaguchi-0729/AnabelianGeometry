/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.GenericFirstRayReconstruction
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenericSourceMarkedCoordinates
public import Nyll.EtaleFundamentalGroups.Inertia.SuppliedFirstCoverSourceRayGroups
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.FirstQuotientKernelRelabel
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceClosure

/-!
# Supplied-source marked degree coordinates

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

attribute [local instance] normalizationCommAlgGaloisAction
attribute [local instance] FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

private theorem arithmeticFirstEquiv_eq_kernelRelabel_of_mk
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
  {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
  (p₁ : Spec (.of F₁) ⟶ U₁) [IsDominant p₁] [IsPreimmersion p₁]
  (hp₁ : p₁ ≫ (j₁ ≫ c₁) = Spec.map (CommRingCat.ofHom (algebraMap k F₁)))
  (p₂ : Spec (.of F₂) ⟶ U₂) [IsDominant p₂] [IsPreimmersion p₂]
  (hp₂ : p₂ ≫ (j₂ ≫ c₂) = Spec.map (CommRingCat.ofHom (algebraMap k F₂)))
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (ξ F₁ Ω₁ ≫ p₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (ξ F₂ Ω₂ ≫ p₂)
local notation "d₁" => genericFirstSourceArithmeticDegree k F₁ (j₁ ≫ c₁) p₁
local notation "d₂" => genericFirstSourceArithmeticDegree k F₂ (j₂ ≫ c₂) p₂
local notation "v₁" => genericSourcePlaceEquiv c₁ j₁ p₁ hp₁
local notation "v₂" => genericSourcePlaceEquiv c₂ j₂ p₂ hp₂
local notation "m₁" => genericSourceBoundaryModulus c₁ j₁ p₁ hp₁
local notation "m₂" => genericSourceBoundaryModulus c₂ j₂ p₂ hp₂
local notation "ι₁" => genericSourceDegreeFirstEquiv p₁ k κ (j₁ ≫ c₁) hp₁
local notation "ι₂" => genericSourceDegreeFirstEquiv p₂ k κ (j₂ ≫ c₂) hp₂
local notation "hker₁" =>
  (Eq.symm (genericSourceArithmeticDegree_ker_commonClosure p₁ k κ (j₁ ≫ c₁) hp₁))
local notation "hker₂" =>
  (Eq.symm (genericSourceArithmeticDegree_ker_commonClosure p₂ k κ (j₂ ≫ c₂) hp₂))

variable
  (e : ArithmeticQuotient sigma (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
      (ξ F₁(SeparableClosure F₁) ≫ p₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
      (ξ F₂(SeparableClosure F₂) ≫ p₂)).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
      (ξ F₂(SeparableClosure F₂) ≫ p₂)) (e x) =
    arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
      (ξ F₁(SeparableClosure F₁) ≫ p₁)) x)

local notation "eκ" => firstEquivOfMarked sigma π₁ π₂ e he

local notation "πc₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (@AlgebraicGeometry.Scheme.genericExtensionMorphism U₁ inferInstance Ω₁ inferInstance
    (EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ Ω₁))
local notation "πc₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (@AlgebraicGeometry.Scheme.genericExtensionMorphism U₂ inferInstance Ω₂ inferInstance
    (EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ Ω₂))
local notation "M₁" => sourceGenericPointMixedEquiv p₁ k κ (j₁ ≫ c₁) sigma
local notation "M₂" => sourceGenericPointMixedEquiv p₂ k κ (j₂ ≫ c₂) sigma
local notation "A₁" => sourceGenericPointFirstEquiv p₁ k κ (j₁ ≫ c₁)
local notation "A₂" => sourceGenericPointFirstEquiv p₂ k κ (j₂ ≫ c₂)
/-- The supplied marked map in the actual canonical generic-point
coordinates of the same native closures. -/
def genericCanonicalMarkedEquiv :
    ArithmeticQuotient sigma (πc₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (πc₂).toMonoidHom.ker :=
  (M₁).symm.trans (e.trans M₂)

local notation "eC" => genericCanonicalMarkedEquiv k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e

omit [IsSepClosed κ] [AlgebraicGeometry.IsIntegral C₁] [IsNormalIntegral C₁]
    [AlgebraicGeometry.IsIntegral C₂] [IsNormalIntegral C₂] [IsAffine U₁] [IsNormalIntegral U₁]
    [IsAffine U₂] [IsNormalIntegral U₂] [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [GeometricallyIntegral c₁] [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₂] [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)] [Algebra k F₁]
    [Algebra k F₂] in
include he in
/-- The actual generic-point coordinate change preserves the original
finite-field arithmetic marking. -/
theorem genericCanonicalMarked_over_base
    (x : ArithmeticQuotient sigma (πc₁).toMonoidHom.ker) :
    arithmeticProjection sigma πc₂ (eC x) = arithmeticProjection sigma πc₁ x := by
  change arithmeticProjection sigma πc₂ (M₂ (e ((M₁).symm x))) = _
  rw [sourceGenericPointMixedEquiv_over_base, he]
  have h := sourceGenericPointMixedEquiv_over_base p₁ k κ (j₁ ≫ c₁) sigma ((M₁).symm x)
  rw [(M₁).apply_symm_apply] at h
  exact h.symm

local notation "heC" => genericCanonicalMarked_over_base
  k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e he
local notation "eκC" => firstEquivOfMarked sigma πc₁ πc₂ eC heC

omit [IsSepClosed κ] [AlgebraicGeometry.IsIntegral C₁] [IsNormalIntegral C₁]
    [AlgebraicGeometry.IsIntegral C₂] [IsNormalIntegral C₂] [IsAffine U₁] [IsNormalIntegral U₁]
    [IsAffine U₂] [IsNormalIntegral U₂] [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [GeometricallyIntegral c₁] [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₂] [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)] [Algebra k F₁]
    [Algebra k F₂] in
/-- The induced first maps commute through the actual original
generic-point comparison on both sides. -/
theorem genericCanonicalMarked_first
    (x : ArithmeticFirstQuotient (π₁).toMonoidHom.ker) :
    A₂ (eκ x) = eκC (A₁ x) := by
  obtain ⟨z, rfl⟩ := firstProjection_surjective (π₁).toMonoidHom.ker sigma x
  have hcompare : eC (M₁ z) = M₂ (e z) := by
    change M₂ (e ((M₁).symm (M₁ z))) = _
    rw [(M₁).symm_apply_apply]
  calc
    A₂ (eκ (firstProjection (π₁).toMonoidHom.ker sigma z)) =
        firstProjection (πc₂).toMonoidHom.ker sigma (M₂ (e z)) := by
      rw [firstEquivOfMarked_firstProjection]
      exact (sourceGenericPointMixedEquiv_firstProjection p₂ k κ (j₂ ≫ c₂) sigma (e z)).symm
    _ = firstProjection (πc₂).toMonoidHom.ker sigma (eC (M₁ z)) :=
      congrArg (firstProjection (πc₂).toMonoidHom.ker sigma) hcompare.symm
    _ = eκC (firstProjection (πc₁).toMonoidHom.ker sigma (M₁ z)) :=
      (firstEquivOfMarked_firstProjection sigma πc₁ πc₂ eC heC (M₁ z)).symm
    _ = eκC (A₁ (firstProjection (π₁).toMonoidHom.ker sigma z)) :=
      congrArg eκC (sourceGenericPointMixedEquiv_firstProjection
        p₁ k κ (j₁ ≫ c₁) sigma z)

/-- The same original first map in native degree coordinates. The
coordinate change is induced solely by the proved kernel equalities. -/
def genericMarkedDegreeFirstEquivOfSigma :
    ArithmeticFirstQuotient (d₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (d₂).toMonoidHom.ker :=
  arithmeticFirstEquivRelabel hker₁ hker₂ eκ

local notation "eD" => genericMarkedDegreeFirstEquivOfSigma k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma e he

omit [IsSepClosed κ] [AlgebraicGeometry.IsIntegral C₁] [IsNormalIntegral C₁]
    [AlgebraicGeometry.IsIntegral C₂] [IsNormalIntegral C₂] [IsAffine U₁] [IsAffine U₂]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁] [IsProper c₂]
    [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂] [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)] in
/-- The native first map retains the actual mixed-quotient representative. -/
theorem genericMarkedDegreeFirstEquivOfSigma_firstProjection
    (g : ArithmeticQuotient sigma (π₁).toMonoidHom.ker) :
    eD (ι₁ (firstProjection (π₁).toMonoidHom.ker sigma g)) =
      ι₂ (firstProjection (π₂).toMonoidHom.ker sigma (e g)) := by
  have hι₁ : ι₁ = arithmeticFirstKernelRelabel hker₁ :=
    arithmeticFirstEquiv_eq_kernelRelabel_of_mk hker₁ ι₁
      (fun a => genericSourceDegreeFirstEquiv_mk p₁ k κ (j₁ ≫ c₁) hp₁ a)
  have hι₂ : ι₂ = arithmeticFirstKernelRelabel hker₂ :=
    arithmeticFirstEquiv_eq_kernelRelabel_of_mk hker₂ ι₂
      (fun a => genericSourceDegreeFirstEquiv_mk p₂ k κ (j₂ ≫ c₂) hp₂ a)
  have h := arithmeticFirstEquivRelabel_apply hker₁ hker₂ eκ
    (firstProjection (π₁).toMonoidHom.ker sigma g)
  rw [firstEquivOfMarked_firstProjection] at h
  exact (congrArg eD (DFunLike.congr_fun hι₁ _)).trans
    (h.trans (DFunLike.congr_fun hι₂ _).symm)

omit [IsSepClosed κ] [AlgebraicGeometry.IsIntegral C₁] [IsNormalIntegral C₁]
    [AlgebraicGeometry.IsIntegral C₂] [IsNormalIntegral C₂] [IsAffine U₁] [IsAffine U₂]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁] [IsProper c₂]
    [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂] [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)] in
/-- The same marked mixed map preserves the native Frobenius-degree label. -/
theorem genericMarkedDegreeFirstEquivOfSigma_over_base
    (g : ArithmeticFirstQuotient (d₁).toMonoidHom.ker) :
    arithmeticFirstProjection d₂ (eD g) = arithmeticFirstProjection d₁ g := by
  obtain ⟨a, rfl⟩ := (ι₁).surjective g
  have hι₁ : ι₁ = arithmeticFirstKernelRelabel hker₁ :=
    arithmeticFirstEquiv_eq_kernelRelabel_of_mk hker₁ ι₁
      (fun a => genericSourceDegreeFirstEquiv_mk p₁ k κ (j₁ ≫ c₁) hp₁ a)
  have hι₂ : ι₂ = arithmeticFirstKernelRelabel hker₂ :=
    arithmeticFirstEquiv_eq_kernelRelabel_of_mk hker₂ ι₂
      (fun a => genericSourceDegreeFirstEquiv_mk p₂ k κ (j₂ ≫ c₂) hp₂ a)
  have heq : eD (ι₁ a) = ι₂ (eκ a) :=
    (congrArg eD (DFunLike.congr_fun hι₁ a)).trans
      ((arithmeticFirstEquivRelabel_apply hker₁ hker₂ eκ a).trans
        (DFunLike.congr_fun hι₂ (eκ a)).symm)
  have targetDegree := genericSourceDegreeFirstEquiv_over_base
    p₂ k κ (j₂ ≫ c₂) hp₂ (eκ a)
  have sourceDegree := genericSourceDegreeFirstEquiv_over_base
    p₁ k κ (j₁ ≫ c₁) hp₁ a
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
theorem genericMarkedDegreeFirstEquivOfSigma_abelian :
    arithmeticAbelianEquivOfFirst (d₁).toMonoidHom.ker (d₂).toMonoidHom.ker eD =
      arithmeticAbelianEquivOfMarked sigma π₁ π₂ e he :=
  arithmeticAbelianEquivOfFirst_relabel hker₁ hker₂ eκ

end AnabelianGeometry.FiniteField
