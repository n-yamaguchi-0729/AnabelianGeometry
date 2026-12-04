/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Pi1.Tame.ClosedPointFrobenius
public import Nyll.EtaleFundamentalGroups.Inertia.RationalPointResidueGalois
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusTower
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.ArtinFrobeniusDetection
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.RationalClosedPointEquivalence
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointResidueDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticSection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Curve
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import
  Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusSeparation
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Separable

/-!
# The original rational-point Frobenius and its ray Artin value

The existing rational-point/degree-one closed-point equivalence supplies the
actual center and residue degree. A residue embedding and the comparison of
the original point maps are constructed internally. The finite-field tower
formula then identifies the residue Frobenius with the SAME base Frobenius.
The original closed-point Artin comparison applies to any specified path.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  Inertia.smoothOpenCurve

variable {k : Type u} [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "η" => U.genericExtensionMorphism (SeparableClosure F)
local notation "Πt" => π₁ᵗ(c, j, η)


/-- The original ray Artin value at the actual degree-one interior place
of a rational point. -/
noncomputable def rationalPointRayFrobenius
    (P : {P : Spec (.of k) ⟶ U // P ≫ (j ≫ c) = 𝟙 _}) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    LocalClassFieldTheory.localAbsoluteAbelianProfinite F ⧸
      FunctionField.RayClass.artinRaySubgroup (Inertia.openSourceBoundaryModulus c j) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact FunctionField.RayClass.arithmeticRayFrobenius (Inertia.openSourceBoundaryModulus c j)
    (Inertia.rationalPointEquivDegreeOneInteriorPlace c j P).val
    (Inertia.rationalPointEquivDegreeOneInteriorPlace c j P).property.1

omit [IsNormalIntegral U] in
open scoped BigOperators in
/-- The original rational-point ray values separate points when the
actual boundary has total residue degree greater than one. -/
theorem rationalPointRayFrobenius_injective :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    (1 : ℤ) < ∑ v ∈ (Inertia.openSourceBoundaryModulus c j).support, (v.deg : ℤ) →
      Function.Injective (fun P =>
        (rationalPointRayFrobenius c j P :
          LocalClassFieldTheory.localAbsoluteAbelianProfinite F ⧸
            FunctionField.RayClass.artinRaySubgroup (Inertia.openSourceBoundaryModulus c j))) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors hdegree P Q h
  let e := Inertia.rationalPointEquivDegreeOneInteriorPlace c j
  apply e.injective
  apply Subtype.ext
  have hq : ((e Q).val.deg : ℤ) <
      ∑ v ∈ (Inertia.openSourceBoundaryModulus c j).support, (v.deg : ℤ) := by
    rw [(e Q).property.2, Nat.cast_one]
    exact hdegree
  exact FunctionField.RayClass.eq_of_arithmeticRayFrobenius_eq_of_support_degree
    (Inertia.openSourceBoundaryModulus c j) (e P).val (e Q).val
    (e P).property.1 (e Q).property.1 hq h

/-- The original point map evaluated at the base Frobenius gives the
original Artin value of its actual degree-one closed center. The residue
embedding, residue degree, and point-map comparison are supplied internally. -/
theorem tameRationalPointGaloisFrobenius_eq_artin
    (P : {P : Spec (.of k) ⟶ U // P ≫ (j ≫ c) = 𝟙 _}) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    let _ : Fintype k := Fintype.ofFinite k
    ∀ (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
      (tP : fiber (ξ k κ ≫ P.val) ≅ fiber η),
      TopologicalAbelianization.mk Πt (tameProjection c j η
          (repointedFieldPointGaloisHom k κ P.val η tP
            (FiniteField.frobeniusAlgEquivOfAlgebraic k κ))) =
        tameClosedPointArtinFrobenius c j
          (Inertia.rationalPointEquivDegreeOneClosedPoint (j ≫ c) P).val := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
    finiteBase κ fieldκ baseAlgebraκ baseClosure closedκ tP
  let x := (Inertia.rationalPointEquivDegreeOneClosedPoint (j ≫ c) P).val
  let v := Inertia.closedPointPlace (j ≫ c) x
  let : Finite v.ResidueField := FunctionField.finite_residueField k F v
  let : Fintype v.ResidueField := Fintype.ofFinite v.ResidueField
  let i : v.ResidueField →ₐ[k] κ := IsSepClosed.lift
  let : Algebra v.ResidueField κ := i.toRingHom.toAlgebra
  have : IsScalarTower k v.ResidueField κ :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  have : IsSepClosure v.ResidueField κ :=
    ⟨IsSepClosure.sep_closed k,
      Algebra.isSeparable_tower_top_of_isSeparable k v.ResidueField κ⟩
  have hcenter : P.val (IsLocalRing.closedPoint k) = x.val :=
    (Inertia.rationalPointEquivDegreeOneClosedPoint_apply_val (j ≫ c) P).symm
  obtain ⟨tR, htR⟩ :=
    Inertia.exists_repointedResidueGaloisHom_eq_rationalPoint_restrictScalars
      (j ≫ c) x P.val P.property hcenter κ η tP
  have hFrob : (FiniteField.frobeniusAlgEquivOfAlgebraic v.ResidueField κ).restrictScalars k =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ := by
    rw [FiniteField.frobeniusAlgEquiv_restrictScalars,
      show Module.finrank k v.ResidueField = 1 from
        (Inertia.rationalPointEquivDegreeOneClosedPoint (j ≫ c) P).property,
      pow_one]
  have hpoint := htR (FiniteField.frobeniusAlgEquivOfAlgebraic v.ResidueField κ)
  rw [hFrob] at hpoint
  calc
    TopologicalAbelianization.mk Πt (tameProjection c j η
        (repointedFieldPointGaloisHom k κ P.val η tP
          (FiniteField.frobeniusAlgEquivOfAlgebraic k κ))) =
        TopologicalAbelianization.mk Πt (tameProjection c j η
          (repointedFieldPointGaloisHom v.ResidueField κ
            (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η tR
            (FiniteField.frobeniusAlgEquivOfAlgebraic v.ResidueField κ))) :=
      congrArg (fun a : π₁ᵉᵗ(η) =>
        TopologicalAbelianization.mk Πt (tameProjection c j η a)) hpoint.symm
    _ = tameClosedPointArtinFrobenius c j x :=
      tameClosedPointGaloisFrobenius_eq_artin c j x κ tR

end EtaleFundamentalGroups.Tame
