/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.MarkedRayClass
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFullAbelianization
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.RationalPointFrobenius
public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.ArtinFrobeniusDetection
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.RationalClosedPointEquivalence
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticSection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The actual ray Frobenius under the marked point correspondence

The geometric-section criterion returns a conjugacy of original point maps
on one base Galois group in the canonical first quotient. Evaluating that
conjugacy at the SAME base Frobenius, taking the already owned full-abelian
projection, and applying the actual rational-point Artin comparison proves
the corresponding value of the already constructed marked ray map.

The premise is the precise point-map conclusion of the existing criterion.
No arithmetic decomposition-image comparison, ray-Frobenius comparison,
residue-point presentation, or extra first-quotient map is assumed here.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  Inertia.smoothOpenCurve

variable {k : Type u} [Field k] [Finite k]
  (κ : Type u) [Field κ] [Algebra k κ] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsAlgClosed κ]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁]
  (c₂ : X₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂]

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism (SeparableClosure F₁)
local notation "η₂" => U₂.genericExtensionMorphism (SeparableClosure F₂)
local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ η₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ η₂
local notation "D₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)
local notation "D₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂)
local notation "m₁" => Inertia.openSourceBoundaryModulus c₁ j₁
local notation "m₂" => Inertia.openSourceBoundaryModulus c₂ j₂

variable (sigma : Set ℕ)
  (Φ : ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₁ j₁
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₂ j₂
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))).toMonoidHom.ker)
  (hΦ : ∀ g, arithmeticProjection sigma
      (tameArithmeticProjection k κ c₂ j₂
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))) (Φ g) =
    arithmeticProjection sigma
      (tameArithmeticProjection k κ c₁ j₁
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))) g)

/-- The actual first-quotient point correspondence determines the original
ray Frobenius under the SAME marked mixed isomorphism. Both original closed
centers, their residue degrees, and their Artin comparisons come from the
input rational points and the existing suppliers. -/
theorem markedRayClassEquiv_rationalPointFrobenius
    (P : {P : Spec (.of k) ⟶ U₁ // P ≫ (j₁ ≫ c₁) = 𝟙 _})
    (Q : {Q : Spec (.of k) ⟶ U₂ // Q ≫ (j₂ ≫ c₂) = 𝟙 _}) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
      [FunctionField k F₁] [HasPrincipalDivisors k F₁]
      [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
      [FunctionField k F₂] [HasPrincipalDivisors k F₂]
      (tP : fiber (ξ k κ ≫ P.val) ≅ fiber η₁)
      (tQ : fiber (ξ k κ ≫ Q.val) ≅ fiber η₂),
    let x := (Inertia.rationalPointEquivDegreeOneClosedPoint (j₁ ≫ c₁) P).val
    let y := (Inertia.rationalPointEquivDegreeOneClosedPoint (j₂ ≫ c₂) Q).val
    let vx := Inertia.closedPointPlace (j₁ ≫ c₁) x
    let vy := Inertia.closedPointPlace (j₂ ≫ c₂) y
    let hx : m₁ vx = 0 := (Inertia.openSourceBoundaryModulus_eq_zero_iff c₁ j₁ vx).mpr
      (Inertia.closedPointPlace_not_mem_openSourceBoundary c₁ j₁ x)
    let hy : m₂ vy = 0 := (Inertia.openSourceBoundaryModulus_eq_zero_iff c₂ j₂ vy).mpr
      (Inertia.closedPointPlace_not_mem_openSourceBoundary c₂ j₂ y)
    (∃ δ : ArithmeticFirstQuotient D₂, ∀ σ : Gal(κ/k),
      firstEquivOfMarked sigma π₁ π₂ Φ hΦ
          (arithmeticFirstMk D₁ (tameProjection c₁ j₁ η₁
            (repointedFieldPointGaloisHom k κ P.val η₁ tP σ))) =
        δ * arithmeticFirstMk D₂ (tameProjection c₂ j₂ η₂
          (repointedFieldPointGaloisHom k κ Q.val η₂ tQ σ)) * δ⁻¹) →
      markedRayClassEquiv κ c₁ j₁ c₂ j₂ sigma Φ hΦ
          (FunctionField.RayClass.arithmeticRayFrobenius m₁ vx hx) =
        FunctionField.RayClass.arithmeticRayFrobenius m₂ vy hy := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁
    principalDivisors₁ rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂
    tP tQ x y vx vy hx hy hconj
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨δ, hδ⟩ := hconj
  have h := congrArg (arithmeticFirstToAbelianization D₂)
    (hδ (FiniteField.frobeniusAlgEquivOfAlgebraic k κ))
  have hab : originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
      (TopologicalAbelianization.mk (π₁ᵗ(c₁, j₁, η₁)) (tameProjection c₁ j₁ η₁
        (repointedFieldPointGaloisHom k κ P.val η₁ tP
          (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)))) =
      TopologicalAbelianization.mk (π₁ᵗ(c₂, j₂, η₂)) (tameProjection c₂ j₂ η₂
        (repointedFieldPointGaloisHom k κ Q.val η₂ tQ
          (FiniteField.frobeniusAlgEquivOfAlgebraic k κ))) := by
    rw [originalAbelianEquivOfMarked_apply_mk]
    simpa only [map_mul, map_inv, arithmeticFirstToAbelianization_apply_mk,
      mul_inv_cancel_comm] using h
  apply rayClassToTameAbelian_injective c₂ j₂
  rw [markedRayClassEquiv_tameAbelian]
  change originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
    (tameClosedPointArtinFrobenius c₁ j₁ x) = tameClosedPointArtinFrobenius c₂ j₂ y
  rw [← tameRationalPointGaloisFrobenius_eq_artin c₁ j₁ P κ tP,
    ← tameRationalPointGaloisFrobenius_eq_artin c₂ j₂ Q κ tQ]
  exact hab

end EtaleFundamentalGroups.Tame
