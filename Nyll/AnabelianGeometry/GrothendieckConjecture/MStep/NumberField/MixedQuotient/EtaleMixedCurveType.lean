/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.GeometricOuterMixedCongr
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.FiniteField.OriginalOpenBoundaryGeometry
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRationalPointNeighborhoods
public import Nyll.AnabelianGeometry.WeightFiltration.TameMarkedCharZeroType
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OuterUnivMixedComparison
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Curve type from a marked mixed étale outer class in characteristic zero -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open EtaleFundamentalGroups.Tame ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable (k : Type) [Field k] [CharZero k] [Field.FG k]
  {C D X Y : Scheme} [IsIntegral C] [IsIntegral D] [IsIntegral X] [IsIntegral Y]
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
  [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  [GeometricallyIntegral c] [GeometricallyIntegral d]
  (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
  {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

local notation "K" => AlgebraicClosure k
local notation "p" => arithmeticFundamentalGroupHom k K (j ≫ c) x
local notation "q" => arithmeticFundamentalGroupHom k K (i ≫ d) y

/-- The étale mixed outer class determines both genus and geometric boundary count
from hyperbolicity of the source, including the distinction between zero and one cusp. -/
theorem etaleMixedOuter_curveType_of_hyperbolic
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ))
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime)
    (Ψ : OuterEquiv (arithmeticProjection sigma p).toMonoidHom
      (arithmeticProjection sigma q).toMonoidHom) :
    (SmoothProperCurve.geometricGenus k c, Nat.card (GeometricBoundaryPoint k K c j)) =
      (SmoothProperCurve.geometricGenus k d, Nat.card (GeometricBoundaryPoint k K d i)) := by
  have : IsNoetherian C := LocallyOfFiniteType.isNoetherian c
  have : IsNoetherian D := LocallyOfFiniteType.isNoetherian d
  have : IsNoetherian X := LocallyOfFiniteType.isNoetherian j
  have : IsNoetherian Y := LocallyOfFiniteType.isNoetherian i
  have h : 2 < 2 * SmoothProperCurve.geometricGenus k c +
      Nat.card (GeometricBoundaryPoint k K c j) := by omega
  let a := tameArithmeticProjection k K c j x
  let b := tameArithmeticProjection k K d i y
  let T := etaleTameMixedOuterEquivOfCharZero k c d j i x y sigma Ψ
  let e : OverQuotientEquiv (arithmeticProjection sigma a).toMonoidHom
      (arithmeticProjection sigma b).toMonoidHom := Quotient.out T
  exact (tameMarked_hyperbolic_iff_and_type_of_charZero
    k K c d j i x y sigma Set.univ (Set.subset_univ _) hPrime
    (TwoPrimeSet.outerUnivEquivOfMixed sigma a b e.val)
    (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma a b e.val e.property)).2 h

/-- In the nonproper case, a marked étale mixed isomorphism makes both curves affine.
In particular the target needs no independent boundary or hyperbolicity hypothesis. -/
theorem etaleMixedOuter_affine_of_nonempty_boundary
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ))
    (hBoundary : Nonempty (GeometricBoundaryPoint k K c j))
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime)
    (Ψ : OuterEquiv (arithmeticProjection sigma p).toMonoidHom
      (arithmeticProjection sigma q).toMonoidHom) :
    IsAffine X ∧ IsAffine Y := by
  have ht := etaleMixedOuter_curveType_of_hyperbolic k c d j i x y hHyper sigma hPrime Ψ
  have hr : Nat.card (GeometricBoundaryPoint k K c j) =
      Nat.card (GeometricBoundaryPoint k K d i) := congrArg Prod.snd ht
  have hy : 0 < Nat.card (GeometricBoundaryPoint k K d i) := by
    rw [← hr]
    exact Nat.card_pos_iff.mpr ⟨hBoundary, finite_geometricBoundaryPoint k K c j⟩
  exact ⟨isAffine_of_nonempty_curve_boundary k K c j
      ((geometricBoundaryPoint_nonempty_iff_range_compl k K c j).mp hBoundary),
    isAffine_of_nonempty_curve_boundary k K d i
      ((geometricBoundaryPoint_nonempty_iff_range_compl k K d i).mp
        (Nat.card_pos_iff.mp hy).1)⟩

end AnabelianGeometry.ArithmeticIsomorphisms
