/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.OriginalArithmeticDegree
public import Nyll.ProCGroups.Abelian.FirstQuotientKernelRelabel
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldFunctoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Arithmetic degree for the original canonical generic source

The literal generic-stalk map supplies the structural coefficient square.
It identifies the native ray-degree kernel with the arithmetic kernel in
any common separable closure of the finite constants. The resulting first
quotient comparison keeps each original fundamental-group representative
and carries the original arithmetic label to its Frobenius degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open TopologicalSpace ProCGroups.Abelian LocalClassFieldTheory ClassFormation

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

namespace FieldSourceDegreeCore

variable (k F Ω κ : Type u) [Field k] [Finite k] [Field F] [Field Ω] [Field κ]
  [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
  [IsSepClosure F Ω] [IsSepClosed Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  (f : X ⟶ Spec (.of k)) (p : Spec (.of F) ⟶ X) [IsDominant p] [IsPreimmersion p]
  (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k F)))

local notation "π" => arithmeticFundamentalGroupHom k κ f (ξ F Ω ≫ p)
local notation "d" => originalArithmeticDegree k F Ω f p

include hp in
/-- The original source square proves equality of the two actual geometric kernels. -/
theorem geometricKernel : (d).toMonoidHom.ker = (π).toMonoidHom.ker := by
  have hbase : (ξ F Ω ≫ p) ≫ f = ξ k Ω :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun q : Spec (.of F) ⟶ Spec (.of k) => ξ F Ω ≫ q) hp).trans
        (fieldGeometricPoint_comp k F Ω))
  exact originalArithmeticDegree_ker_commonClosure k F Ω f p κ hbase

/-- The first-quotient comparison together with its equality on original representatives. -/
opaque firstData :
    {e : ArithmeticFirstQuotient (π).toMonoidHom.ker ≃ₜ*
        ArithmeticFirstQuotient (d).toMonoidHom.ker //
      ∀ g : π₁ᵉᵗ(ξ F Ω ≫ p),
        e (arithmeticFirstMk (π).toMonoidHom.ker g) =
          arithmeticFirstMk (d).toMonoidHom.ker g} :=
  @arithmeticFirstKernelRelabelData _ _ _ _
    (π).toMonoidHom.ker (d).toMonoidHom.ker
    (MonoidHom.normal_ker (π).toMonoidHom) (MonoidHom.normal_ker (d).toMonoidHom)
    (geometricKernel k F Ω κ f p hp).symm

/-- First quotients for a supplied field source, with its coefficient structures retained. -/
def firstEquiv :
    ArithmeticFirstQuotient (π).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (d).toMonoidHom.ker :=
  (firstData k F Ω κ f p hp).val

/-- The supplied-source comparison fixes the original group representatives. -/
theorem firstEquiv_mk (g : π₁ᵉᵗ(ξ F Ω ≫ p)) :
    firstEquiv k F Ω κ f p hp (arithmeticFirstMk (π).toMonoidHom.ker g) =
      arithmeticFirstMk (d).toMonoidHom.ker g :=
  (firstData k F Ω κ f p hp).property g

end FieldSourceDegreeCore

variable (k κ : Type u) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U]
  (f : U ⟶ Spec (.of k))

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "π" => arithmeticFundamentalGroupHom k κ f (U.genericExtensionMorphism Ω)
local notation "d" => originalArithmeticDegree k F Ω f p

omit [Finite k] [IsNormalIntegral U] in
private theorem canonicalSource_base :
    let _ : Algebra k U.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k (SeparableClosure U.functionField) :=
      ((algebraMap U.functionField (SeparableClosure U.functionField)).comp
        (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField (SeparableClosure U.functionField) :=
      IsScalarTower.of_algebraMap_eq' rfl
    (ξ F Ω ≫ p) ≫ f = ξ k Ω := by
  intro baseAlgebra closureAlgebra tower
  rw [Category.assoc, fromSpecStalk_genericPoint_comp_base f]
  change Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k F)) =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  rw [← Spec.map_comp]
  rfl

/-- The native arithmetic degree is exactly the common-closure
arithmetic label followed by its canonical Frobenius degree. -/
theorem canonicalSourceArithmeticDegree_eq_commonClosure :
    let _ : Algebra k U.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k (SeparableClosure U.functionField) :=
      ((algebraMap U.functionField (SeparableClosure U.functionField)).comp
        (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField (SeparableClosure U.functionField) :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Fintype k := Fintype.ofFinite k
    d = (residueAbsoluteDegreeIn k κ).comp π := by
  intro baseAlgebra closureAlgebra tower
  exact originalArithmeticDegree_eq_commonClosure k F Ω f p κ (canonicalSource_base k f)

/-- Both arithmetic markings have the same original geometric subgroup. -/
theorem canonicalSourceArithmeticDegree_ker_commonClosure :
    let _ : Algebra k U.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k (SeparableClosure U.functionField) :=
      ((algebraMap U.functionField (SeparableClosure U.functionField)).comp
        (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField (SeparableClosure U.functionField) :=
      IsScalarTower.of_algebraMap_eq' rfl
    (d).toMonoidHom.ker = (π).toMonoidHom.ker := by
  intro baseAlgebra closureAlgebra tower
  exact originalArithmeticDegree_ker_commonClosure k F Ω f p κ (canonicalSource_base k f)

/-- The common-closure first quotient and native degree first quotient
are identified through the proved equality of their original kernels. -/
def canonicalSourceDegreeFirstEquiv :
    let _ : Algebra k U.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k (SeparableClosure U.functionField) :=
      ((algebraMap U.functionField (SeparableClosure U.functionField)).comp
        (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField (SeparableClosure U.functionField) :=
      IsScalarTower.of_algebraMap_eq' rfl
    ArithmeticFirstQuotient (π).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (d).toMonoidHom.ker := by
  intro baseAlgebra closureAlgebra tower
  exact FieldSourceDegreeCore.firstEquiv k F Ω κ f p
    (fromSpecStalk_genericPoint_comp_base f)

/-- The first-quotient comparison fixes each original representative. -/
theorem canonicalSourceDegreeFirstEquiv_apply_mk (g : π₁ᵉᵗ(U.genericExtensionMorphism Ω)) :
    let _ : Algebra k U.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k (SeparableClosure U.functionField) :=
      ((algebraMap U.functionField (SeparableClosure U.functionField)).comp
        (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField (SeparableClosure U.functionField) :=
      IsScalarTower.of_algebraMap_eq' rfl
    canonicalSourceDegreeFirstEquiv k κ f (arithmeticFirstMk (π).toMonoidHom.ker g) =
      arithmeticFirstMk (d).toMonoidHom.ker g := by
  intro baseAlgebra closureAlgebra tower
  exact FieldSourceDegreeCore.firstEquiv_mk k F Ω κ f p
    (fromSpecStalk_genericPoint_comp_base f) g

/-- The comparison retains the same arithmetic label measured in the
canonical Frobenius coordinate. -/
theorem canonicalSourceDegreeFirstEquiv_over_base :
    let _ : Algebra k U.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k (SeparableClosure U.functionField) :=
      ((algebraMap U.functionField (SeparableClosure U.functionField)).comp
        (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField (SeparableClosure U.functionField) :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ g : ArithmeticFirstQuotient (π).toMonoidHom.ker,
    let _ : Fintype k := Fintype.ofFinite k
    arithmeticFirstProjection d (canonicalSourceDegreeFirstEquiv k κ f g) =
      residueAbsoluteDegreeIn k κ (arithmeticFirstProjection π g) := by
  intro baseAlgebra closureAlgebra tower g hk
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (π).toMonoidHom.ker) g
  have hmk := canonicalSourceDegreeFirstEquiv_apply_mk k κ f a
  have hdegree := congrArg
    (fun h : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* ZHatMul => h a)
    (canonicalSourceArithmeticDegree_eq_commonClosure k κ f)
  exact (congrArg (arithmeticFirstProjection d) hmk).trans
    ((arithmeticFirstProjection_apply_mk d a).trans
      (hdegree.trans (congrArg (residueAbsoluteDegreeIn k κ)
        (arithmeticFirstProjection_apply_mk π a)).symm))

end EtaleFundamentalGroups.Inertia
