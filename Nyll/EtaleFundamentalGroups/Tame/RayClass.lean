/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildRayComparison
public import Nyll.ProCGroups.Abelian.FirstQuotientAbelianization
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation

/-!
# The actual tame fundamental group and the reduced Artin ray group

The abelianization of the fibre-functor tame fundamental group is identified
with the reduced ray quotient by the existing boundary-wild comparison.
The comparison retains the original generic Galois representatives and the
arithmetic Frobenius degree. An arithmetic-degree-marked mixed isomorphism
of the actual tame groups consequently gives a degree-preserving ray-group
isomorphism. No closed-point or decomposition-group reconstruction is assumed
or asserted by this extraction.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open TopologicalSpace LocalClassFieldTheory ClassFormation
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

section OneCurve

variable {k : Type u} [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "Πt" => π₁ᵗ(c, j, η)
local notation "B" => BoundaryWildQuotient k F Ω c j p
local notation "m" => Inertia.openSourceBoundaryModulus c j
local notation "R" => localAbsoluteAbelianProfinite F ⧸ FunctionField.RayClass.artinRaySubgroup m
local notation "Ab" => ProCGroups.Abelian.TopologicalAbelianization.mk

/-- The abelianized automorphism group of the actual tame fibre functor is
isomorphic to the reduced ray quotient of the original function field. -/
def tameRayEquiv :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    TopologicalAbelianization Πt ≃ₜ* R := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact (TopologicalAbelianization.congr (tameQuotientEquiv c j).symm).trans
      (boundaryWildRayEquiv c j)

/-- The actual tame group maps to the ray group by its own abelianization. -/
def tameRayHom :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Πt →ₜ* R := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact (ContinuousMonoidHom.ofClass (tameRayEquiv c j)).comp
      (TopologicalAbelianization.mkₜ Πt)

/-- This comparison retains the original étale ray map on every representative. -/
theorem tameRayHom_projection :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    ∀ (γ : π₁ᵉᵗ(η)),
    tameRayHom c j (tameProjection c j η γ) = originalBoundaryRayHom c j γ := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors γ
  change boundaryWildRayEquiv c j
    (Ab B ((tameQuotientEquiv c j).symm (tameProjection c j η γ))) = _
  have hquot := congrArg (tameQuotientEquiv c j).symm
    (tameQuotientEquiv_projection c j γ)
  have hrepresentative :
      (tameQuotientEquiv c j).symm (tameProjection c j η γ) =
        boundaryWildProjection k F Ω c j p γ :=
    hquot.symm.trans ((tameQuotientEquiv c j).symm_apply_apply _)
  exact congrArg (fun b : B => boundaryWildRayEquiv c j (Ab B b)) hrepresentative

/-- A generic absolute Galois element retains its literal global ray class. -/
theorem tameRayHom_fieldSource :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    ∀ (σ : Gal(Ω/F)),
    tameRayHom c j (tameProjection c j η (fieldSourceAbsoluteGaloisHom F Ω p σ)) =
      QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup m) (Ab Gal(Ω/F) σ) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors σ
  exact (tameRayHom_projection c j (fieldSourceAbsoluteGaloisHom F Ω p σ)).trans
    (originalBoundaryRayHom_fieldSource c j σ)

/-- Every reduced ray class is the image of an actual tame automorphism. -/
theorem tameRayHom_surjective :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Function.Surjective (tameRayHom c j) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact (tameRayEquiv c j).surjective.comp (TopologicalAbelianization.surjective_mk Πt)

/-- Subgroup images, including the actual normalization decomposition images,
commute with the tame-to-ray comparison. -/
theorem tameRayHom_subgroup :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    ∀ (H : Subgroup π₁ᵉᵗ(η)),
    (H.map (tameProjection c j η).toMonoidHom).map (tameRayHom c j).toMonoidHom =
      H.map (originalBoundaryRayHom c j).toMonoidHom := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors H
  have h : (tameRayHom c j).toMonoidHom.comp (tameProjection c j η).toMonoidHom =
      (originalBoundaryRayHom c j).toMonoidHom := by
    ext γ
    exact tameRayHom_projection c j γ
  exact (Subgroup.map_map H (tameRayHom c j).toMonoidHom
    (tameProjection c j η).toMonoidHom).trans
      (congrArg (fun q : π₁ᵉᵗ(η) →* R => H.map q) h)

/-- Arithmetic degree on the actual tame group, computed in the original ray quotient. -/
def tameArithmeticDegree :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Πt →ₜ* ZHatMul := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  let degree : R →ₜ* ZHatMul :=
    { toMonoidHom := FunctionField.RayClass.rayAbelianDegree m
      continuous_toFun := FunctionField.RayClass.continuous_rayAbelianDegree m }
  exact degree.comp (tameRayHom c j)

/-- The same degree on the tame abelianization is its canonical continuous lift. -/
theorem tameRayEquiv_degree :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    ∀ (a : TopologicalAbelianization Πt),
    FunctionField.RayClass.rayAbelianDegree m (tameRayEquiv c j a) =
      TopologicalAbelianization.lift (tameArithmeticDegree c j) a := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors a
  obtain ⟨γ, rfl⟩ := TopologicalAbelianization.surjective_mk Πt a
  rfl

section FullConstants

variable [GeometricallyIntegral (j ≫ c)]

/-- The computed tame degree is the original arithmetic Frobenius label;
no replacement arithmetic marking is assumed. -/
theorem tameArithmeticDegree_projection :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    let _ : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
    let _ : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (γ : π₁ᵉᵗ(η)),
    tameArithmeticDegree c j (tameProjection c j η γ) =
      originalArithmeticDegree k F Ω (j ≫ c) p γ := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors closureAlgebra
      closureTower γ
  change FunctionField.RayClass.rayAbelianDegree m
    (tameRayHom c j (tameProjection c j η γ)) = _
  exact (congrArg (FunctionField.RayClass.rayAbelianDegree m)
    (tameRayHom_projection c j γ)).trans (boundaryWildRayEquiv_degree c j γ)

end FullConstants
end OneCurve

section MarkedMixed

variable {k : Type u} [Field k] [Finite k]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁]
  (c₂ : X₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂]

local notation "η₁" => U₁.genericExtensionMorphism (SeparableClosure U₁.functionField)
local notation "η₂" => U₂.genericExtensionMorphism (SeparableClosure U₂.functionField)
local notation "Π₁" => π₁ᵗ(c₁, j₁, η₁)
local notation "Π₂" => π₁ᵗ(c₂, j₂, η₂)
local notation "m₁" => Inertia.openSourceBoundaryModulus c₁ j₁
local notation "m₂" => Inertia.openSourceBoundaryModulus c₂ j₂
local notation "R₁" => localAbsoluteAbelianProfinite U₁.functionField ⧸
  FunctionField.RayClass.artinRaySubgroup m₁
local notation "R₂" => localAbsoluteAbelianProfinite U₂.functionField ⧸
  FunctionField.RayClass.artinRaySubgroup m₂
local notation "d₁" => tameArithmeticDegree c₁ j₁
local notation "d₂" => tameArithmeticDegree c₂ j₂

variable (sigma : Set ℕ)

local notation "a[" e "," he "]" =>
  arithmeticAbelianEquivOfMarked sigma d₁ d₂ e he

/-- A marked mixed isomorphism of the actual tame groups supplies an isomorphism
of their reduced Artin ray groups through the intrinsic first quotient. -/
def tameRayEquivOfMarked :
    let _ : Algebra k U₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k U₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) U₁.functionField]
      [IsScalarTower k (RatFunc k) U₁.functionField]
      [FunctionField k U₁.functionField] [HasPrincipalDivisors k U₁.functionField]
      [Algebra (RatFunc k) U₂.functionField]
      [IsScalarTower k (RatFunc k) U₂.functionField]
      [FunctionField k U₂.functionField] [HasPrincipalDivisors k U₂.functionField]
      (e : ArithmeticQuotient sigma (d₁).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (d₂).toMonoidHom.ker)
      (_he : ∀ z, arithmeticProjection sigma d₂ (e z) = arithmeticProjection sigma d₁ z),
    R₁ ≃ₜ* R₂ := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
    rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ e he
  exact (tameRayEquiv c₁ j₁).symm.trans ((a[e, he]).trans (tameRayEquiv c₂ j₂))

/-- The ray isomorphism is the abelianized map extracted from the given mixed map. -/
theorem tameRayEquivOfMarked_abelian :
    let _ : Algebra k U₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k U₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) U₁.functionField]
      [IsScalarTower k (RatFunc k) U₁.functionField]
      [FunctionField k U₁.functionField] [HasPrincipalDivisors k U₁.functionField]
      [Algebra (RatFunc k) U₂.functionField]
      [IsScalarTower k (RatFunc k) U₂.functionField]
      [FunctionField k U₂.functionField] [HasPrincipalDivisors k U₂.functionField]
      (e : ArithmeticQuotient sigma (d₁).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (d₂).toMonoidHom.ker)
      (he : ∀ z, arithmeticProjection sigma d₂ (e z) = arithmeticProjection sigma d₁ z),
    ∀ (z : TopologicalAbelianization Π₁),
    tameRayEquivOfMarked c₁ j₁ c₂ j₂ sigma e he (tameRayEquiv c₁ j₁ z) =
      tameRayEquiv c₂ j₂ (a[e, he] z) := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
      rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ e he z
  change tameRayEquiv c₂ j₂
    (a[e, he] ((tameRayEquiv c₁ j₁).symm (tameRayEquiv c₁ j₁ z))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

/-- Equality of mixed classes gives equality of the actual tame ray classes
under the reconstructed ray isomorphism. -/
theorem tameRayEquivOfMarked_mk_of_mixed_eq :
    let _ : Algebra k U₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k U₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) U₁.functionField]
      [IsScalarTower k (RatFunc k) U₁.functionField]
      [FunctionField k U₁.functionField] [HasPrincipalDivisors k U₁.functionField]
      [Algebra (RatFunc k) U₂.functionField]
      [IsScalarTower k (RatFunc k) U₂.functionField]
      [FunctionField k U₂.functionField] [HasPrincipalDivisors k U₂.functionField]
      (e : ArithmeticQuotient sigma (d₁).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (d₂).toMonoidHom.ker)
      (he : ∀ z, arithmeticProjection sigma d₂ (e z) = arithmeticProjection sigma d₁ z),
    ∀ (g : Π₁) (h : Π₂)
      (_hgh : e (arithmeticMk sigma (d₁).toMonoidHom.ker g) =
        arithmeticMk sigma (d₂).toMonoidHom.ker h),
    tameRayEquivOfMarked c₁ j₁ c₂ j₂ sigma e he (tameRayHom c₁ j₁ g) =
      tameRayHom c₂ j₂ h := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
      rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ e he g h hgh
  change tameRayEquivOfMarked c₁ j₁ c₂ j₂ sigma e he
    (tameRayEquiv c₁ j₁ (TopologicalAbelianization.mk Π₁ g)) = _
  rw [tameRayEquivOfMarked_abelian c₁ j₁ c₂ j₂ sigma e he
    (TopologicalAbelianization.mk Π₁ g)]
  apply congrArg (tameRayEquiv c₂ j₂)
  apply arithmeticAbelianEquivOfFirst_mk_of_first_eq
  have hf := firstEquivOfMarked_firstProjection sigma d₁ d₂ e he
    (arithmeticMk sigma (d₁).toMonoidHom.ker g)
  simpa only [hgh, firstProjection_apply_mk] using hf

/-- The ray isomorphism preserves the actual arithmetic degree of every ray class. -/
theorem tameRayEquivOfMarked_degree :
    let _ : Algebra k U₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k U₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) U₁.functionField]
      [IsScalarTower k (RatFunc k) U₁.functionField]
      [FunctionField k U₁.functionField] [HasPrincipalDivisors k U₁.functionField]
      [Algebra (RatFunc k) U₂.functionField]
      [IsScalarTower k (RatFunc k) U₂.functionField]
      [FunctionField k U₂.functionField] [HasPrincipalDivisors k U₂.functionField]
      (e : ArithmeticQuotient sigma (d₁).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (d₂).toMonoidHom.ker)
      (he : ∀ z, arithmeticProjection sigma d₂ (e z) = arithmeticProjection sigma d₁ z),
    ∀ (z : R₁),
    FunctionField.RayClass.rayAbelianDegree m₂
      (tameRayEquivOfMarked c₁ j₁ c₂ j₂ sigma e he z) =
        FunctionField.RayClass.rayAbelianDegree m₁ z := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
      rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ e he z
  let b := (tameRayEquiv c₁ j₁).symm z
  have h := arithmeticAbelianEquivOfMarked_character sigma d₁ d₂ e he
    (ContinuousMonoidHom.id ZHatMul) b
  change TopologicalAbelianization.lift d₂ (a[e, he] b) =
    TopologicalAbelianization.lift d₁ b at h
  calc
    FunctionField.RayClass.rayAbelianDegree m₂
        (tameRayEquivOfMarked c₁ j₁ c₂ j₂ sigma e he z) =
        TopologicalAbelianization.lift d₂ (a[e, he] b) := tameRayEquiv_degree c₂ j₂ (a[e, he] b)
    _ = TopologicalAbelianization.lift d₁ b := h
    _ = FunctionField.RayClass.rayAbelianDegree m₁ (tameRayEquiv c₁ j₁ b) :=
      (tameRayEquiv_degree c₁ j₁ b).symm
    _ = FunctionField.RayClass.rayAbelianDegree m₁ z :=
      congrArg (FunctionField.RayClass.rayAbelianDegree m₁)
        ((tameRayEquiv c₁ j₁).apply_symm_apply z)

end MarkedMixed

end EtaleFundamentalGroups.Tame
