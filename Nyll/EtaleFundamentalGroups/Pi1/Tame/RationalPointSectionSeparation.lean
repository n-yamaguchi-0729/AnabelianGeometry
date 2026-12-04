/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Pi1.Tame.GeometricBoundaryPointSeparation
public import Nyll.ClassFieldTheory.Algebra.GaloisRestrictionFinrankOne
public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusTower

/-!
# Separation of the actual point maps on one base Galois group

The original degree-one residue-field Galois groups are identified with
one fixed base Galois group by the existing scalar-restriction equivalences.
The original finite-field tower formula sends the same base Frobenius to
the actual residue Frobenius at each point. A simultaneous conjugacy of
the original point maps in the existing first arithmetic quotient gives
equality in the full tame arithmetic abelianization by the canonical
projection, and the proved point separation applies.

The statement allows any specified normal subgroup of the original tame
group; in particular it applies to the original geometric kernel.
It does not construct geometric sections or replace either quotient.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  Inertia.smoothOpenCurve

variable {k : Type u} [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [GeometricallyIntegral c]
  [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (Ωb : Type u) [Field Ωb] [Algebra U.functionField Ωb] [Algebra k Ωb]
  [IsSepClosed Ωb]

local notation "F" => U.functionField
local notation "C" => separableClosure k Ωb
local notation "Y" => (pullback c (specMap k C) : Scheme)
local notation "pr" => pullback.fst c (specMap k C)
local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω

/-- Simultaneously conjugate first-quotient point maps, indexed by the
same base Galois group through the actual degree-one restriction equivalences,
come from the same degree-one closed point when the actual geometric
boundary has at least three points. The normal subgroup is the same one
used by the existing quotient and its original projection. -/
theorem rationalClosedPoints_eq_of_arithmeticFirstPointMaps_conjugate_of_geometric_card
    (D : Subgroup (π₁ᵗ(c, j, U.genericExtensionMorphism (SeparableClosure U.functionField))))
    [D.Normal]
    (hthree : 3 ≤ Nat.card {z : closedPoints Y |
      z.val ∉ Set.range (pullback.snd j pr)}) (x y : closedPoints U) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [IsScalarTower k F Ωb] [Algebra (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F] [FunctionField k F] [HasPrincipalDivisors k F]
      (hx : (Inertia.closedPointPlace (j ≫ c) x).deg = 1)
      (hy : (Inertia.closedPointPlace (j ≫ c) y).deg = 1),
    let vx := Inertia.closedPointPlace (j ≫ c) x
    let vy := Inertia.closedPointPlace (j ≫ c) y
    let : Finite vx.ResidueField := FunctionField.finite_residueField k F vx
    let : Fintype vx.ResidueField := Fintype.ofFinite vx.ResidueField
    let : Finite vy.ResidueField := FunctionField.finite_residueField k F vy
    let : Fintype vy.ResidueField := Fintype.ofFinite vy.ResidueField
    ∀ (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
      [Algebra vx.ResidueField κ] [IsScalarTower k vx.ResidueField κ]
      [IsSepClosure vx.ResidueField κ]
      [Algebra vy.ResidueField κ] [IsScalarTower k vy.ResidueField κ]
      [IsSepClosure vy.ResidueField κ]
      (tx : fiber (ξ vx.ResidueField κ ≫ Inertia.closedPointPlaceResiduePoint (j ≫ c) x) ≅
        fiber η)
      (ty : fiber (ξ vy.ResidueField κ ≫ Inertia.closedPointPlaceResiduePoint (j ≫ c) y) ≅
        fiber η),
    let ex := ClassFieldTheory.galoisRestrictScalarsEquivOfFinrankOne
      (E := κ) (show Module.finrank k vx.ResidueField = 1 from hx)
    let ey := ClassFieldTheory.galoisRestrictScalarsEquivOfFinrankOne
      (E := κ) (show Module.finrank k vy.ResidueField = 1 from hy)
    (∃ δ : ArithmeticFirstQuotient D, ∀ σ : Gal(κ/k),
      arithmeticFirstMk D (tameProjection c j η
        (repointedFieldPointGaloisHom vx.ResidueField κ
          (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η tx (ex.symm σ))) =
      δ * arithmeticFirstMk D (tameProjection c j η
        (repointedFieldPointGaloisHom vy.ResidueField κ
          (Inertia.closedPointPlaceResiduePoint (j ≫ c) y) η ty (ey.symm σ))) * δ⁻¹) →
      x = y := by
  intro baseAlgebra ambientTower rationalAlgebra rationalTower functionField principalDivisors
    hx hy vx vy finiteResidueX fintypeResidueX finiteResidueY fintypeResidueY
    κ fieldκ baseResidueAlgebra baseResidueClosure closedκ
    residueAlgebraX residueTowerX residueClosureX residueAlgebraY residueTowerY residueClosureY
    tx ty ex ey hconj
  let : Fintype k := Fintype.ofFinite k
  have hfx : ex.symm (FiniteField.frobeniusAlgEquivOfAlgebraic k κ) =
      FiniteField.frobeniusAlgEquivOfAlgebraic vx.ResidueField κ := by
    apply ex.injective
    rw [ex.apply_symm_apply]
    change FiniteField.frobeniusAlgEquivOfAlgebraic k κ =
      (FiniteField.frobeniusAlgEquivOfAlgebraic vx.ResidueField κ).restrictScalars k
    rw [FiniteField.frobeniusAlgEquiv_restrictScalars,
      show Module.finrank k vx.ResidueField = 1 from hx, pow_one]
  have hfy : ey.symm (FiniteField.frobeniusAlgEquivOfAlgebraic k κ) =
      FiniteField.frobeniusAlgEquivOfAlgebraic vy.ResidueField κ := by
    apply ey.injective
    rw [ey.apply_symm_apply]
    change FiniteField.frobeniusAlgEquivOfAlgebraic k κ =
      (FiniteField.frobeniusAlgEquivOfAlgebraic vy.ResidueField κ).restrictScalars k
    rw [FiniteField.frobeniusAlgEquiv_restrictScalars,
      show Module.finrank k vy.ResidueField = 1 from hy, pow_one]
  obtain ⟨δ, hδ⟩ := hconj
  have h := hδ (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  rw [hfx, hfy] at h
  have hab := abelianization_eq_of_arithmeticFirst_conjugate D
    (tameProjection c j η (repointedFieldPointGaloisHom vx.ResidueField κ
      (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η tx
      (FiniteField.frobeniusAlgEquivOfAlgebraic vx.ResidueField κ)))
    (tameProjection c j η (repointedFieldPointGaloisHom vy.ResidueField κ
      (Inertia.closedPointPlaceResiduePoint (j ≫ c) y) η ty
      (FiniteField.frobeniusAlgEquivOfAlgebraic vy.ResidueField κ))) δ h
  exact rationalClosedPoints_eq_of_tameGaloisFrobenius_eq_of_geometric_card c j Ωb
    hthree x y hx hy κ κ tx ty hab

end EtaleFundamentalGroups.Tame
