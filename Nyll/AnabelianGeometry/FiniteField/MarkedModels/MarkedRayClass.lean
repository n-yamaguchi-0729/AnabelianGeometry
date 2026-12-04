/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFullAbelianization
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.ArtinFrobeniusDetection

/-!
# The original ray map induced by the marked mixed isomorphism

At one finite constant field, the actual marked mixed isomorphism supplies
the canonical first map and hence the original full arithmetic abelian map.
The existing ray-to-tame equivalence transports that same map to the original
ray quotients. Its normalized degree is the original marked arithmetic degree:
geometric integrality supplies the full-constants comparison internally.

This construction does not require a place correspondence, decomposition-image
transport, or a constant-stage transfer square. Those are separate remaining
inputs for multiplicative reconstruction, not assumptions in this map.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  Inertia.smoothOpenCurve

section OneCurve

variable {k : Type u} [Field k] [Finite k]
  (κ : Type u) [Field κ] [Algebra k κ] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsAlgClosed κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyIntegral (j ≫ c)]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "m" => Inertia.openSourceBoundaryModulus c j
local notation "R" => localAbsoluteAbelianProfinite F ⧸ FunctionField.RayClass.artinRaySubgroup m
local notation "πt" => tameArithmeticProjection k κ c j η

/-- The original ray comparison carries the actual normalized degree to the same arithmetic
marking, measured in the specified constant closure. Full constants and cancellation of the
base-point correction are proved by the existing original arithmetic-degree suppliers. -/
theorem rayClassToTameAbelian_marked_degree :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    let _ : Fintype k := Fintype.ofFinite k
    ∀ a : R,
      TopologicalAbelianization.lift (residueAbsoluteDegreeIn k κ)
          (TopologicalAbelianization.map πt (rayClassToTameAbelian c j a)) =
        FunctionField.RayClass.rayAbelianDegree m a := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors finiteBase a
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  let : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective
    (FunctionField.RayClass.artinRaySubgroup m) a
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk Gal(Ω/F) b
  rw [rayClassToTameAbelian_absolute_mk, TopologicalAbelianization.map_apply_mk,
    TopologicalAbelianization.lift_apply_mk]
  change residueAbsoluteDegreeIn k κ
    (tameArithmeticProjection k κ c j (ξ F Ω ≫ p)
      (tameProjection c j (ξ F Ω ≫ p)
        (fieldSourceAbsoluteGaloisHom F Ω p σ))) = _
  rw [tameArithmeticProjection_apply_projection]
  have hbase : (ξ F Ω ≫ p) ≫ (j ≫ c) = ξ k Ω := by
    rw [Category.assoc, fromSpecStalk_genericPoint_comp_base, ← Spec.map_comp]
    exact congrArg (fun f : k →+* Ω => Spec.map (CommRingCat.ofHom f))
      (IsScalarTower.algebraMap_eq k F Ω).symm
  have hfull : ∀ z : F, IsAlgebraic k z → z ∈ (algebraMap k F).range :=
    GeometricallyIntegral.genericFieldSource_fullConstants (j ≫ c) p
      (fromSpecStalk_genericPoint_comp_base (j ≫ c))
  calc
    residueAbsoluteDegreeIn k κ
        (arithmeticFundamentalGroupHom k κ (j ≫ c) (ξ F Ω ≫ p)
          (fieldSourceAbsoluteGaloisHom F Ω p σ)) =
        FunctionField.absoluteConstantDegree k F Ω σ :=
      arithmeticDegree_fieldSource_eq_absoluteConstantDegree k F Ω (j ≫ c) p κ hbase σ
    _ = (FunctionField.fullConstantDegreeData k F Ω).degree σ :=
      (FunctionField.fullConstantDegreeData_eq_absoluteConstantDegree k F Ω hfull σ).symm
    _ = FunctionField.RayClass.rayAbelianDegree m
        (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup m)
          (TopologicalAbelianization.mk Gal(Ω/F) σ)) := rfl

end OneCurve

section MatchedCurves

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
local notation "m₁" => Inertia.openSourceBoundaryModulus c₁ j₁
local notation "m₂" => Inertia.openSourceBoundaryModulus c₂ j₂
local notation "R₁" => localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁
local notation "R₂" => localAbsoluteAbelianProfinite F₂ ⧸ FunctionField.RayClass.artinRaySubgroup m₂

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

/-- The actual marked mixed map induces a continuous isomorphism of the
original ray quotients at this same finite constant field. The first map is
the existing canonical map induced internally by the original mixed map. -/
noncomputable def markedRayClassEquiv :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
      [FunctionField k F₁] [HasPrincipalDivisors k F₁]
      [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
      [FunctionField k F₂] [HasPrincipalDivisors k F₂],
    R₁ ≃ₜ* R₂ := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁
    principalDivisors₁ rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂
  exact (rayClassTameAbelianEquiv c₁ j₁).trans
    ((originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ).trans
      (rayClassTameAbelianEquiv c₂ j₂).symm)

omit [IsAlgClosed κ] in
/-- The ray comparison uses exactly the original full arithmetic abelian
map induced by the given mixed map. -/
theorem markedRayClassEquiv_tameAbelian :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
      [FunctionField k F₁] [HasPrincipalDivisors k F₁]
      [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
      [FunctionField k F₂] [HasPrincipalDivisors k F₂]
      (a : R₁),
    rayClassToTameAbelian c₂ j₂
        (markedRayClassEquiv κ c₁ j₁ c₂ j₂ sigma Φ hΦ a) =
      originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
        (rayClassToTameAbelian c₁ j₁ a) := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁
    principalDivisors₁ rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ a
  rw [← rayClassTameAbelianEquiv_apply c₂ j₂]
  change rayClassTameAbelianEquiv c₂ j₂
    ((rayClassTameAbelianEquiv c₂ j₂).symm
      (originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
        (rayClassTameAbelianEquiv c₁ j₁ a))) = _
  rw [ContinuousMulEquiv.apply_symm_apply, rayClassTameAbelianEquiv_apply]

variable [GeometricallyIntegral (j₁ ≫ c₁)] [GeometricallyIntegral (j₂ ≫ c₂)]

/-- The reconstructed ray map retains the original normalized arithmetic
degree. This is a consequence of the original marked mixed map and geometric
integrality, not a separate degree-compatibility premise. -/
theorem markedRayClassEquiv_degree :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
      [FunctionField k F₁] [HasPrincipalDivisors k F₁]
      [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
      [FunctionField k F₂] [HasPrincipalDivisors k F₂]
      (a : R₁),
    FunctionField.RayClass.rayAbelianDegree m₂
        (markedRayClassEquiv κ c₁ j₁ c₂ j₂ sigma Φ hΦ a) =
      FunctionField.RayClass.rayAbelianDegree m₁ a := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁
    principalDivisors₁ rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ a
  let _ : Fintype k := Fintype.ofFinite k
  calc
    FunctionField.RayClass.rayAbelianDegree m₂
        (markedRayClassEquiv κ c₁ j₁ c₂ j₂ sigma Φ hΦ a) =
        TopologicalAbelianization.lift (residueAbsoluteDegreeIn k κ)
          (TopologicalAbelianization.map π₂ (rayClassToTameAbelian c₂ j₂
            (markedRayClassEquiv κ c₁ j₁ c₂ j₂ sigma Φ hΦ a))) :=
      (rayClassToTameAbelian_marked_degree κ c₂ j₂ _).symm
    _ = TopologicalAbelianization.lift (residueAbsoluteDegreeIn k κ)
        (TopologicalAbelianization.map π₁ (rayClassToTameAbelian c₁ j₁ a)) := by
      rw [markedRayClassEquiv_tameAbelian, originalAbelianEquivOfMarked_over_base]
    _ = FunctionField.RayClass.rayAbelianDegree m₁ a :=
      rayClassToTameAbelian_marked_degree κ c₁ j₁ a

end MatchedCurves

end EtaleFundamentalGroups.Tame
