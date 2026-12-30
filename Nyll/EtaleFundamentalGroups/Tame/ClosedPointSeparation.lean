/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusSeparation
public import Nyll.EtaleFundamentalGroups.Tame.ArtinFrobeniusDetection

/-!
# Original closed points separated by their tame Artin Frobenius

The actual ray-to-tame comparison is injective. The original Artin-kernel
calculation therefore separates closed points directly in the full tame
arithmetic abelianization. The residue degrees are retained over the original
finite base field, including a boundary that does not split there.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve TopologicalSpace LocalClassFieldTheory ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  Inertia.smoothOpenCurve

variable {k : Type u} [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω
local notation "Πt" => π₁ᵗ(c, j, η)
local notation "m" => Inertia.openSourceBoundaryModulus c j

/-- Equality of the original tame arithmetic Artin values separates
closed points under the original boundary-degree bound. -/
theorem tameClosedPointArtinFrobenius_eq_iff_of_support_degree
    (x y : closedPoints U) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    ((Inertia.closedPointPlace (j ≫ c) y).deg : ℤ) <
        ∑ v ∈ (m).support, (v.deg : ℤ) →
      (tameClosedPointArtinFrobenius c j x = tameClosedPointArtinFrobenius c j y ↔
        x = y) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors hdegree
  constructor
  · intro h
    apply Inertia.closedPointPlace_injective (j ≫ c)
    apply FunctionField.RayClass.eq_of_arithmeticRayFrobenius_eq_of_support_degree m
      (Inertia.closedPointPlace (j ≫ c) x) (Inertia.closedPointPlace (j ≫ c) y)
      ((Inertia.openSourceBoundaryModulus_eq_zero_iff c j _).mpr
        (Inertia.closedPointPlace_not_mem_openSourceBoundary c j x))
      ((Inertia.openSourceBoundaryModulus_eq_zero_iff c j _).mpr
        (Inertia.closedPointPlace_not_mem_openSourceBoundary c j y)) hdegree
    exact rayClassToTameAbelian_injective c j h
  · rintro rfl
    rfl

/-- For degree-one original closed points, a boundary of total residue
degree greater than one makes the actual tame Artin map injective. -/
theorem tameRationalClosedPointArtinFrobenius_injective :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    (1 : ℤ) < ∑ v ∈ (m).support, (v.deg : ℤ) →
      Function.Injective (fun x : {x : closedPoints U //
        (Inertia.closedPointPlace (j ≫ c) x).deg = 1} =>
          tameClosedPointArtinFrobenius c j x.val) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors hboundary x y h
  apply Subtype.ext
  have hdegree : ((Inertia.closedPointPlace (j ≫ c) y.val).deg : ℤ) <
      ∑ v ∈ (m).support, (v.deg : ℤ) := by
    rw [y.property, Nat.cast_one]
    exact hboundary
  exact (tameClosedPointArtinFrobenius_eq_iff_of_support_degree c j x.val y.val hdegree).mp h

end EtaleFundamentalGroups.Tame
