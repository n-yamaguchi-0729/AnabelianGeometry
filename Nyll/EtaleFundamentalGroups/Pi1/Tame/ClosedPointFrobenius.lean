/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointArtinFrobenius
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.ArtinFrobeniusDetection
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# The actual point Frobenius in the tame arithmetic abelianization

At an original closed point, the transported residue-field Frobenius has
the original local Artin value in the full abelianization of the actual
tame fundamental group. A normalization prime and a compatible comparison
are constructed by the closed-point decomposition theorem. Any specified
comparison has the same abelian image, by the actual inner-conjugation
formula for the two fiber comparisons.

This identifies the point-section Frobenius itself, rather than an
arbitrary global element with the same arithmetic degree.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve TopologicalSpace LocalClassFieldTheory
open ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  Inertia.smoothOpenCurve FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

variable {k : Type u} [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "Πt" => π₁ᵗ(c, j, η)
local notation "m" => Inertia.openSourceBoundaryModulus c j
local notation "Ab" => TopologicalAbelianization.mk

/-- For every specified geometric comparison, the actual residue-point
Frobenius maps to the same original closed-point Artin value in the full
arithmetic abelianization of the tame group. -/
theorem tameClosedPointGaloisFrobenius_eq_artin (x : closedPoints U) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    let v := Inertia.closedPointPlace (j ≫ c) x
    let : Finite v.ResidueField := FunctionField.finite_residueField k F v
    let : Fintype v.ResidueField := Fintype.ofFinite v.ResidueField
    ∀ (κ : Type u) [Field κ] [Algebra v.ResidueField κ]
      [IsSepClosure v.ResidueField κ] [IsSepClosed κ]
      (t₀ : fiber (ξ v.ResidueField κ ≫ Inertia.closedPointPlaceResiduePoint (j ≫ c) x) ≅
        fiber η),
      Ab Πt (tameProjection c j η
        (repointedFieldPointGaloisHom v.ResidueField κ
          (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η t₀
          (FiniteField.frobeniusAlgEquivOfAlgebraic v.ResidueField κ))) =
        tameClosedPointArtinFrobenius c j x := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
    v finiteResidue fintypeResidue κ fieldκ residueAlgebra residueClosure closedκ t₀
  have hv : m v = 0 :=
    (Inertia.openSourceBoundaryModulus_eq_zero_iff c j v).mpr
      (Inertia.closedPointPlace_not_mem_openSourceBoundary c j x)
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal (integralClosure v.toValuationSubring Ω)
  have : Q.IsMaximal := hQ
  obtain ⟨t, d, hd, hray⟩ :=
    Inertia.exists_closedPoint_frobenius_decomposition_ray (j ≫ c) x m hv κ Q
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic v.ResidueField κ
  let q : π₁ᵉᵗ(η) →* TopologicalAbelianization Πt :=
    (Ab Πt).comp (tameProjection c j η).toMonoidHom
  have hchosen : q (repointedFieldPointGaloisHom v.ResidueField κ
      (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η t σ) =
        tameClosedPointArtinFrobenius c j x := by
    change Ab Πt (tameProjection c j η
      (repointedFieldPointGaloisHom v.ResidueField κ
        (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η t σ)) = _
    rw [hd, ← rayClassToTameAbelian_absolute_mk c j d.val]
    change rayClassToTameAbelian c j
      (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup m)
        (localAbsoluteAbelianizationQuotientMap F d.val)) = _
    rw [hray]
    rfl
  let a : π₁ᵉᵗ(η) := Aut.of (t.symm ≪≫ t₀)
  have hconj : repointedFieldPointGaloisHom v.ResidueField κ
      (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η t₀ σ =
        a * repointedFieldPointGaloisHom v.ResidueField κ
          (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η t σ * a⁻¹ :=
    continuousConjAut_eq_conj t t₀
      (fieldSourceAbsoluteGaloisHom v.ResidueField κ
        (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) σ)
  change q (repointedFieldPointGaloisHom v.ResidueField κ
    (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η t₀ σ) = _
  rw [hconj, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  exact hchosen

end EtaleFundamentalGroups.Tame
