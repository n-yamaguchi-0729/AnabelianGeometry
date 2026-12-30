/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.OpenBoundary
public import Nyll.AlgebraicCurves.Models.Ramification.FiniteEtaleRiemannHurwitz
public import Nyll.AlgebraicCurves.Models.Ramification.FiniteCurveBoundaryMap
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality
public import Mathlib.Data.Nat.Log

/-!
# Boundary counts and the one-puncture test for restricted proper etale covers

All ramification indices are one by the existing geometric etale theorem. The boundary sum
and proper Riemann--Hurwitz therefore compute the open cover without a characteristic-zero
or an assumed tameness hypothesis. The geometric boundary-preimage equality is precisely the
one supplied by restriction of the proper cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open scoped BigOperators

namespace AlgebraicCurve.CurveModel

variable {K F E : Type} [Field K] [IsAlgClosed K]
  [Field F] [Field E] [Algebra K F] [Algebra K E]
  [IsCurveOver K F] [IsCurveOver K E]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K E]
  (M : CurveModel K F) (N : CurveModel K E)
  (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase) [IsFinite d] [Etale d]
  {X Y : Scheme} [Nonempty X] [Nonempty Y]
  (j : X ⟶ M.C) [IsOpenImmersion j] (k : Y ⟶ N.C) [IsOpenImmersion k]
  (hb : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j)

include hb in
/-- Restricting an actual proper etale cover multiplies the boundary count by its degree. -/
theorem openBoundary_card_finiteEtale :
    Nat.card (N.openBoundaryPlaces k) = Nat.card (M.openBoundaryPlaces j) *
      finrankAlong K (M.finiteEtaleFieldMap N d hd) := by
  classical
  let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
  let : Fintype (N.openBoundaryPlaces k) := (N.openBoundaryPlaces_finite k).fintype
  have : IsFiniteEtale d := {}
  have : Surjective d := IsFiniteEtale.surjective d
  let φ := M.finiteCurveFieldMap N d hd d.surjective
  let hφ := M.finiteCurveFieldMap_integral N d hd d.surjective
  let S := (M.openBoundaryPlaces_finite j).toFinset
  let T := (N.openBoundaryPlaces_finite k).toFinset
  have hT : T = boundaryAbove φ hφ S := by
    ext w
    rw [mem_boundaryAbove_iff]
    change w ∈ (N.openBoundaryPlaces_finite k).toFinset ↔ _
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      M.openBoundaryPlaces_eq_restrict_preimage N d hd d.surjective j k hb]
    rfl
  have he (w : Place K E) : Place.ramificationIndexAlong φ w = 1 :=
    M.ramificationIndexAlong_finiteEtaleFieldMap N d hd w
  have hs := sum_boundaryAbove_ramification φ hφ
    (M.finiteCurveFieldMap_finite N d hd d.surjective)
    (M.isSeparable_finiteEtaleFieldMap N d hd) S
  rw [← hT] at hs
  simp only [he, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hn : T.card = S.card * finrankAlong K φ := by exact_mod_cast hs
  have hφeq : φ = M.finiteEtaleFieldMap N d hd := rfl
  rw [hφeq] at hn
  simpa only [T, S, Set.Finite.card_toFinset, Nat.card_eq_fintype_card] using hn

include hb in
/-- The actual restricted etale cover satisfies the open Euler-characteristic formula. -/
theorem two_mul_genus_add_boundary_sub_two_finiteEtale :
    2 * (genusFF K E : ℤ) + Nat.card (N.openBoundaryPlaces k) - 2 =
      (finrankAlong K (M.finiteEtaleFieldMap N d hd) : ℤ) *
        (2 * (genusFF K F : ℤ) + Nat.card (M.openBoundaryPlaces j) - 2) := by
  have hcard := M.openBoundary_card_finiteEtale N d hd j k hb
  have hRH := M.two_mul_genus_sub_two_eq_finiteEtale N d hd
  rw [hcard, Nat.cast_mul]
  nlinarith [hRH]

include hb in
/-- The one-boundary case gives the second type-test exponent for the actual cohomology of the
restricted cover, in arbitrary characteristic. -/
theorem one_boundary_cover_type_test_of_isUnit
    [IsIntegral Y] [CompactSpace Y]
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    (hdegree : 0 < finrankAlong K (M.finiteEtaleFieldMap N d hd))
    (hg : 1 ≤ genusFF K F)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : K)) (hn₁ : 1 < (n : ℕ))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ Y) :
    Nat.log (n : ℕ) (Nat.card (Sheaf.H.{0}
      ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))) 1)) =
      1 + finrankAlong K (M.finiteEtaleFieldMap N d hd) * (2 * genusFF K F - 1) := by
  rw [AnabelianGeometry.GeometricFundamentalGroup.natCard_finiteH1_eq_pow_genus_boundary_of_isUnit
    N k n hn xi, Nat.log_pow hn₁]
  have hcard := M.openBoundary_card_finiteEtale N d hd j k hb
  rw [hr, one_mul] at hcard
  have hRH := M.two_mul_genus_add_boundary_sub_two_finiteEtale N d hd j k hb
  rw [hr, hcard] at hRH
  rw [hcard]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤
    finrankAlong K (M.finiteEtaleFieldMap N d hd)), Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ 2 * genusFF K F), Nat.cast_mul]
  norm_num only [Nat.cast_ofNat] at *
  nlinarith [hRH]

end AlgebraicCurve.CurveModel
