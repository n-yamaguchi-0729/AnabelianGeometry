/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.GeometricBoundaryDegree
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.ClosedPointSeparation
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.ClosedPointFrobenius

/-!
# Rational-point Frobenius separation from the actual geometric boundary

Three points in the actual geometric open complement give the original
boundary-degree bound, even when the boundary does not split over the
finite base field. The existing original tame Artin separation theorem
then separates degree-one closed points. The proved comparison with the
same residue-point Galois Frobenius gives the corresponding conclusion
for arbitrary specified residue closures and fiber comparisons.

No point-section, Artin, or boundary structure is reconstructed here.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups.Abelian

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
local notation "Πt" => π₁ᵗ(c, j, η)
local notation "Ab" => TopologicalAbelianization.mk

/-- A geometric boundary with at least three actual points makes the
original tame Artin values injective on degree-one closed points. -/
theorem tameRationalClosedPointArtinFrobenius_injective_of_geometric_card
    (hthree : 3 ≤ Nat.card {z : closedPoints Y |
      z.val ∉ Set.range (pullback.snd j pr)}) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [IsScalarTower k F Ωb] [Algebra (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F] [FunctionField k F] [HasPrincipalDivisors k F],
      Function.Injective (fun x : {x : closedPoints U //
        (Inertia.closedPointPlace (j ≫ c) x).deg = 1} =>
          tameClosedPointArtinFrobenius c j x.val) := by
  intro baseAlgebra ambientTower rationalAlgebra rationalTower functionField principalDivisors
  exact tameRationalClosedPointArtinFrobenius_injective c j
    (Inertia.one_lt_sum_openSourceBoundary_degrees_of_geometric_card c j Ωb hthree)

/-- The actual residue-point Galois Frobenius values separate degree-one
closed points when the actual geometric boundary has at least three points.
Each residue closure and each comparison is independently specified. -/
theorem rationalClosedPoints_eq_of_tameGaloisFrobenius_eq_of_geometric_card
    (hthree : 3 ≤ Nat.card {z : closedPoints Y |
      z.val ∉ Set.range (pullback.snd j pr)}) (x y : closedPoints U) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [IsScalarTower k F Ωb] [Algebra (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F] [FunctionField k F] [HasPrincipalDivisors k F],
    (Inertia.closedPointPlace (j ≫ c) x).deg = 1 →
    (Inertia.closedPointPlace (j ≫ c) y).deg = 1 →
    let vx := Inertia.closedPointPlace (j ≫ c) x
    let vy := Inertia.closedPointPlace (j ≫ c) y
    let : Finite vx.ResidueField := FunctionField.finite_residueField k F vx
    let : Fintype vx.ResidueField := Fintype.ofFinite vx.ResidueField
    let : Finite vy.ResidueField := FunctionField.finite_residueField k F vy
    let : Fintype vy.ResidueField := Fintype.ofFinite vy.ResidueField
    ∀ (κx κy : Type u) [Field κx] [Field κy]
      [Algebra vx.ResidueField κx] [IsSepClosure vx.ResidueField κx] [IsSepClosed κx]
      [Algebra vy.ResidueField κy] [IsSepClosure vy.ResidueField κy] [IsSepClosed κy]
      (tx : fiber (ξ vx.ResidueField κx ≫ Inertia.closedPointPlaceResiduePoint (j ≫ c) x) ≅
        fiber η)
      (ty : fiber (ξ vy.ResidueField κy ≫ Inertia.closedPointPlaceResiduePoint (j ≫ c) y) ≅
        fiber η),
      Ab Πt (tameProjection c j η
        (repointedFieldPointGaloisHom vx.ResidueField κx
          (Inertia.closedPointPlaceResiduePoint (j ≫ c) x) η tx
          (FiniteField.frobeniusAlgEquivOfAlgebraic vx.ResidueField κx))) =
      Ab Πt (tameProjection c j η
        (repointedFieldPointGaloisHom vy.ResidueField κy
          (Inertia.closedPointPlaceResiduePoint (j ≫ c) y) η ty
          (FiniteField.frobeniusAlgEquivOfAlgebraic vy.ResidueField κy))) → x = y := by
  intro baseAlgebra ambientTower rationalAlgebra rationalTower functionField principalDivisors
    hx hy vx vy finiteResidueX fintypeResidueX finiteResidueY fintypeResidueY
    κx κy fieldκx fieldκy residueAlgebraX residueClosureX closedκx
    residueAlgebraY residueClosureY closedκy tx ty hfrob
  have hartin : tameClosedPointArtinFrobenius c j x =
      tameClosedPointArtinFrobenius c j y :=
    (tameClosedPointGaloisFrobenius_eq_artin c j x κx tx).symm.trans
      (hfrob.trans (tameClosedPointGaloisFrobenius_eq_artin c j y κy ty))
  have heq : (⟨x, hx⟩ : {z : closedPoints U //
      (Inertia.closedPointPlace (j ≫ c) z).deg = 1}) = ⟨y, hy⟩ :=
    tameRationalClosedPointArtinFrobenius_injective_of_geometric_card c j Ωb hthree hartin
  exact congrArg Subtype.val heq

end EtaleFundamentalGroups.Tame
