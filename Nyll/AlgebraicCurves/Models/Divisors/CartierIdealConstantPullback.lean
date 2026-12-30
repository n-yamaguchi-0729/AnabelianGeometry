/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.CartierIdealEquiv
public import Nyll.SchemeTheory.Divisors.ArithmeticBoundaryEtale
public import Nyll.AlgebraicCurves.Models.Ramification.TameMixedInertiaConstantBoundary
public import Nyll.AlgebraicCurves.Places.ConstantExtension.RamificationIndexForgetConstantsEqOneAdjoinRangeEqTop

/-! # Cartier ideals under separable extension of constants -/

@[expose] public section

universe u v w

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AlgebraicCurve.CurveModel

/-- An unramified, locally finite type map preserves the full Cartier
multiplicity at each closed point lying above a closed point. -/
private theorem stalkIdeal_comap_of_unramified
    {K L : Type u} [Field K] [Field L] {F : Type v} {F' : Type w}
    [Field F] [Field F'] [Algebra K F] [Algebra L F']
    (M : CurveModel K F) (N : CurveModel L F') (f : N.C ⟶ M.C)
    [FormallyUnramified f] [LocallyOfFiniteType f]
    (I : M.C.IdealSheafData) (hI : I.IsInvertible)
    (y : closedPoints N.C) (hx : IsClosed ({f y.val} : Set M.C)) :
    (I.comap f).stalkIdeal y.val =
      IsLocalRing.maximalIdeal (N.C.presheaf.stalk y.val) ^
        M.cartierMultiplicity I hI ⟨f y.val, hx⟩ := by
  let x : closedPoints M.C := ⟨f y.val, hx⟩
  let A := M.C.presheaf.stalk x.val
  let B := N.C.presheaf.stalk y.val
  let φ : A →+* B := (f.stalkMap y.val).hom
  let : Algebra A B := φ.toAlgebra
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap y.val).hom)
  have : Algebra.FormallyUnramified A B := FormallyUnramified.stalkMap f y.val
  have : Algebra.EssFiniteType A B := LocallyOfFiniteType.stalkMap f y.val
  have hm : (IsLocalRing.maximalIdeal A).map φ = IsLocalRing.maximalIdeal B :=
    Algebra.FormallyUnramified.map_maximalIdeal
  rw [Scheme.IdealSheafData.stalkIdeal_comap]
  change (I.stalkIdeal x.val).map φ = _
  rw [M.stalkIdeal_eq_maximalIdeal_pow I hI x, Ideal.map_pow, hm]


section Constants

attribute [local instance] CurveModel.isIntegral CurveModel.smooth

variable {K L : Type u} [Field K] [Field L] {F : Type v} {F' : Type w}
    [Field F] [Field F'] [Algebra K L] [Algebra K F] [Algebra L F'] [Algebra K F']
    [Algebra F F'] [IsScalarTower K L F'] [IsScalarTower K F F']
    [Algebra.IsIntegral F F'] [Algebra.IsSeparable K L]
    [HasPrincipalDivisors L F']
    (M : CurveModel K F) (N : CurveModel L F') (f : N.C ⟶ M.C)
    [IsIntegralHom f] [FormallyUnramified f] [LocallyOfFiniteType f]
    (hf : DenseRange f)
    (hfield : ∀ a : F, N.ffEquiv (algebraMap F F' a) = f.denseFieldMap hf (M.ffEquiv a))

include hf hfield in
/-- The pulled-back Cartier ideal is the point-ideal product of the
restricted place coefficients. -/
theorem comap_eq_pointIdealProduct_restrictConstants
    (hgen : Algebra.adjoin F (Set.range (algebraMap L F')) = ⊤)
    (I : M.C.IdealSheafData) (hI : I.IsInvertible) :
    let D := M.cartierModulus I hI
    let E := (Divisor.pullbackConstants L F' D.toDivisor).mapRange Int.toNat rfl
    I.comap f = N.pointIdealProduct E := by
  intro D E
  apply Scheme.IdealSheafData.ext_of_stalkIdeal_eq
  intro y
  by_cases hy : IsClosed ({y} : Set N.C)
  · let z : closedPoints N.C := ⟨y, hy⟩
    have hx : IsClosed ({f y} : Set M.C) := by
      simpa only [Set.image_singleton] using f.isClosedMap {y} hy
    let x : closedPoints M.C := ⟨f y, hx⟩
    have hz := stalkIdeal_comap_of_unramified M N f I hI z hx
    have hres := M.restrictConstants_placeOfPoint_of_functionFieldMap N f hf hfield z hx
    rw [hz, N.pointIdealProduct_stalkIdeal E z]
    congr 1
    change M.cartierMultiplicity I hI x =
      (Divisor.pullbackConstants L F' D.toDivisor (N.placeOfPoint z)).toNat
    rw [Divisor.pullbackConstants_apply,
      Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top hgen,
      Nat.cast_one, one_mul, Modulus.toDivisor_apply, Int.toNat_natCast,
      hres, ← M.placeEquiv_apply, M.cartierModulus_apply, M.placeEquiv.symm_apply_apply]
  · rw [N.pointIdealProduct_stalkIdeal_of_not_closed E y hy, Scheme.IdealSheafData.stalkIdeal_comap]
    have hy' : y = genericPoint N.C := by
      by_contra h
      exact hy (isClosed_singleton_of_ne_genericPoint N.toBase y h)
    have hgen : f y = genericPoint M.C := hy' ▸ f.map_genericPoint_of_denseRange hf
    have hη : I.stalkIdeal (f y) = ⊤ := by
      rw [hgen]
      exact (Ideal.eq_bot_or_top (I.stalkIdeal (genericPoint M.C))).resolve_left
        (hI.stalkIdeal_ne_bot (genericPoint M.C))
    rw [hη, Ideal.map_top]

include hf hfield in
/-- At the level of integral divisors, pullback of an effective Cartier ideal is
the usual conorm over the new constant field. -/
theorem cartierModulus_toDivisor_comap_of_constantExtension
    (hgen : Algebra.adjoin F (Set.range (algebraMap L F')) = ⊤)
    (I : M.C.IdealSheafData) (hI : I.IsInvertible) (hJ : (I.comap f).IsInvertible) :
    (N.cartierModulus (I.comap f) hJ).toDivisor =
      Divisor.pullbackConstants L F' (M.cartierModulus I hI).toDivisor := by
  let D := Divisor.pullbackConstants L F' (M.cartierModulus I hI).toDivisor
  let E := D.mapRange Int.toNat rfl
  have h := M.comap_eq_pointIdealProduct_restrictConstants N f hf hfield hgen I hI
  change I.comap f = N.pointIdealProduct E at h
  have hE : N.cartierModulus (I.comap f) hJ = E := by
    have he (J : N.C.IdealSheafData) (hJ' : J.IsInvertible)
        (hEq : J = N.pointIdealProduct E) : N.cartierModulus J hJ' = E := by
      subst J
      exact N.cartierModulus_pointIdealProduct E
    exact he _ _ h
  rw [hE]
  ext w
  change ((D w).toNat : ℤ) = D w
  apply Int.toNat_of_nonneg
  rw [show D w = Divisor.pullbackConstants L F' (M.cartierModulus I hI).toDivisor w from rfl,
    Divisor.pullbackConstants_apply, Modulus.toDivisor_apply]
  exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

end Constants

end AlgebraicCurve.CurveModel
