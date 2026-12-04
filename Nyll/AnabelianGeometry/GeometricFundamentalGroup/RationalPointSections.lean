/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.RationalPointSectionSeparation

/-!
# Actual marked first-quotient point sections

The tame arithmetic projection supplies the original geometric kernel. Its existing first
arithmetic quotient is used literally. The same residue-point Galois map, reindexed by the
proved degree-one scalar restriction, is a section of the original marked first-quotient
projection. Conjugate such point sections have equal original closed-point centers when the
actual geometric boundary has at least three points.

This file does not reconstruct a section from an abstract group-theoretic criterion; it
concerns the actual sections of the specified original points.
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
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω

/-- The actual degree-one point map, on the single original base Galois group, is a section of
the actual first geometrically abelian projection supplied by the arithmetic marking. -/
theorem tameFirstRationalClosedPointMap_arithmetic (x : closedPoints U) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ (hx : (Inertia.closedPointPlace (j ≫ c) x).deg = 1),
    let v := Inertia.closedPointPlace (j ≫ c) x
    ∀ (κ : Type u) [Field κ] [Algebra k κ] [IsAlgClosure k κ]
      [IsSepClosure k κ] [IsSepClosed κ]
      [Algebra v.ResidueField κ] [IsScalarTower k v.ResidueField κ]
      [IsSepClosure v.ResidueField κ]
      (t : fiber (ξ v.ResidueField κ ≫ Inertia.closedPointPlaceResiduePoint (j ≫ c) x) ≅
        fiber η) (σ : Gal(κ/k)),
    let πt := tameArithmeticProjection k κ c j η
    let D := πt.toMonoidHom.ker
    let e := ClassFieldTheory.galoisRestrictScalarsEquivOfFinrankOne
      (E := κ) (show Module.finrank k v.ResidueField = 1 from hx)
    arithmeticFirstProjection πt
      (arithmeticFirstMk D (tameProjection c j η
        (repointedFieldPointGaloisHom v.ResidueField κ
          (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η t (e.symm σ)))) = σ := by
  intro baseAlgebra hx v κ fieldκ baseResidueAlgebra algebraicClosure
    baseResidueClosure closedκ residueAlgebra residueTower residueClosure t σ πt D e
  rw [arithmeticFirstProjection_apply_mk, tameArithmeticProjection_apply_projection,
    repointedFieldPointGaloisHom_arithmetic k v.ResidueField κ (j ≫ c)
      (Inertia.closedPointPlaceResiduePoint (j ≫ c) x)
      (Inertia.closedPointPlaceResiduePoint_comp_base (j ≫ c) x) η t]
  exact e.apply_symm_apply σ

section PointSeparation

variable [IsNormalIntegral U] [GeometricallyIntegral c] [IsProper c]
  (Ωb : Type u) [Field Ωb] [Algebra U.functionField Ωb] [Algebra k Ωb]
  [IsSepClosed Ωb]

local notation "C" => separableClosure k Ωb
local notation "Y" => (pullback c (specMap k C) : Scheme)
local notation "pr" => pullback.fst c (specMap k C)

/-- Conjugacy of the original marked geometrically abelian point sections separates actual
degree-one closed points under the actual geometric boundary-cardinality hypothesis. The
subgroup is the literal kernel of the tame arithmetic projection. -/
theorem rationalClosedPoints_eq_of_tameFirstPointSections_conjugate_of_geometric_card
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
    ∀ (κ : Type u) [Field κ] [Algebra k κ] [IsAlgClosure k κ]
      [IsSepClosure k κ] [IsSepClosed κ]
      [Algebra vx.ResidueField κ] [IsScalarTower k vx.ResidueField κ]
      [IsSepClosure vx.ResidueField κ]
      [Algebra vy.ResidueField κ] [IsScalarTower k vy.ResidueField κ]
      [IsSepClosure vy.ResidueField κ]
      (tx : fiber (ξ vx.ResidueField κ ≫ Inertia.closedPointPlaceResiduePoint (j ≫ c) x) ≅
        fiber η)
      (ty : fiber (ξ vy.ResidueField κ ≫ Inertia.closedPointPlaceResiduePoint (j ≫ c) y) ≅
        fiber η),
    let πt := tameArithmeticProjection k κ c j η
    let D := πt.toMonoidHom.ker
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
    κ fieldκ baseResidueAlgebra algebraicClosure baseResidueClosure closedκ
    residueAlgebraX residueTowerX residueClosureX residueAlgebraY residueTowerY residueClosureY
    tx ty πt D ex ey hconj
  exact rationalClosedPoints_eq_of_arithmeticFirstPointMaps_conjugate_of_geometric_card
    c j Ωb D hthree x y hx hy κ tx ty hconj

end PointSeparation

end EtaleFundamentalGroups.Tame
