/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveFiniteExtension
public import Nyll.AlgebraicCurves.Places.Ramification.EqFinrankLtTwoMulRamificationIndex
public import Nyll.AlgebraicCurves.Places.Ramification.FinsumRamificationIndexRatFuncSubOneEq
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqDivGcdNatAbsOrd
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq

/-! # Genus of a quadratic cover branched at a separable cubic -/

@[expose] public section

noncomputable section

open Polynomial
open scoped BigOperators

namespace AlgebraicCurve

open _root_.AlgebraicCurve.RationalFunctionField

universe u v

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [DecidableEq (RatFunc k)]
  {F : Type v} [Field F] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F]

private def cubicBranchPlaces (f : k[X]) : Finset (Place k (RatFunc k)) := by
  classical
  exact insert (placeInfty k) (f.roots.toFinset.map ⟨placeOfPoint k, placeOfPoint_injective k⟩)

omit [IsAlgClosed k] [CharZero k] in
private theorem mem_cubicBranchPlaces_placeOfPoint (f : k[X]) (a : k) :
    placeOfPoint k a ∈ cubicBranchPlaces f ↔ a ∈ f.roots := by
  classical
  rw [cubicBranchPlaces, Finset.mem_insert, or_iff_right (placeOfPoint_ne_placeInfty k a)]
  constructor
  · intro ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp ha
    exact (placeOfPoint_injective k hab) ▸ Multiset.mem_toFinset.mp hb
  · intro ha
    exact Finset.mem_map.mpr ⟨a, Multiset.mem_toFinset.mpr ha, rfl⟩

omit [CharZero k] in
private theorem card_cubicBranchPlaces {f : k[X]} (hdeg : f.natDegree = 3) (hsep : f.Separable) :
    (cubicBranchPlaces f).card = 4 := by
  classical
  have hnot : placeInfty k ∉ f.roots.toFinset.map ⟨placeOfPoint k, placeOfPoint_injective k⟩ := by
    intro hi
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
    exact placeOfPoint_ne_placeInfty k a ha
  rw [cubicBranchPlaces, Finset.card_insert_of_notMem hnot, Finset.card_map,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    ← (IsAlgClosed.splits f).natDegree_eq_card_roots, hdeg]

open scoped Classical in
private theorem quadraticCubic_ramificationIndex {f : k[X]}
    (hdeg : f.natDegree = 3) (hsep : f.Separable)
    [IsCurveOver k F]
    [IsSplittingField (RatFunc k) F (X ^ 2 - C (algebraMap k[X] (RatFunc k) f))]
    (hfin : Module.finrank (RatFunc k) F = 2) (w : Place k F) :
    w.ramificationIndex (RatFunc k) =
      if w.restrict (RatFunc k) ∈ cubicBranchPlaces f then 2 else 1 := by
  classical
  have hf : f ≠ 0 := hsep.ne_zero
  rw [w.ramificationIndex_eq_div_gcd_natAbs_ord_of_isSplittingField_X_pow_sub_C
    2 (by norm_num) _ (RatFunc.algebraMap_ne_zero hf) hfin]
  rcases eq_placeOfPoint_or_eq_placeInfty k (w.restrict (RatFunc k)) with ⟨a, ha⟩ | hi
  · rw [ha, ord_placeOfPoint_algebraMap a hf]
    by_cases hr : a ∈ f.roots
    · have hmem := (mem_cubicBranchPlaces_placeOfPoint f a).mpr hr
      rw [ite_eq_left hmem, ← count_roots,
        Multiset.count_eq_one_of_mem (Polynomial.nodup_roots hsep) hr]
      decide
    · have hnot := mt (mem_cubicBranchPlaces_placeOfPoint f a).mp hr
      rw [ite_eq_right hnot, ← count_roots, Multiset.count_eq_zero_of_notMem hr]
      decide
  · have hinfty : placeInfty k ∈ cubicBranchPlaces f := Finset.mem_insert_self _ _
    rw [hi, ord_placeInfty_algebraMap hf, hdeg, ite_eq_left hinfty]
    decide

omit [DecidableEq (RatFunc k)] in
/-- Riemann–Hurwitz for the quadratic splitting field of a separable cubic.
The three simple roots and the point at infinity each give a single point of index two. -/
theorem genusFF_eq_one_of_isSplittingField_quadratic_cubic {f : k[X]}
    (hdeg : f.natDegree = 3) (hsep : f.Separable)
    [IsSplittingField (RatFunc k) F (X ^ 2 - C (algebraMap k[X] (RatFunc k) f))]
    (hfin : Module.finrank (RatFunc k) F = 2) : genusFF k F = 1 := by
  classical
  let _ : IsCurveOver k (RatFunc k) := instIsCurveOverRatFunc k
  let _ : Algebra.EssFiniteType k (RatFunc k) := by
    let _ : Algebra.EssFiniteType k[X] (RatFunc k) :=
      Algebra.EssFiniteType.of_isLocalization (RatFunc k) (nonZeroDivisors k[X])
    exact Algebra.EssFiniteType.comp k k[X] (RatFunc k)
  let _ : IsCurveOver k F := IsCurveOver.of_finite_extension k (RatFunc k) F
  let _ : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let _ : Algebra.IsSeparable (RatFunc k) F := inferInstance
  let re (w : Place k F) := w.ramificationIndex (RatFunc k)
  have hRe (w : Place k F) : re w =
      if w.restrict (RatFunc k) ∈ cubicBranchPlaces f then 2 else 1 :=
    quadraticCubic_ramificationIndex hdeg hsep hfin w
  choose w hw using fun v : Place k (RatFunc k) =>
    (Place.exists_restrict_eq (M := F) v)
  let ew : Place k (RatFunc k) ↪ Place k F := ⟨w, fun a b h => by
    rw [← hw a, ← hw b, h]⟩
  let S := (cubicBranchPlaces f).map ew
  let m (z : Place k F) : ℤ := (re z : ℤ) - 1
  have hsupport : Function.support m ⊆ S := by
    intro z hz
    have hmem : z.restrict (RatFunc k) ∈ cubicBranchPlaces f := by
      by_contra hnot
      exact hz (by simp only [m, hRe, ite_eq_right hnot, Nat.cast_one, sub_self])
    let v := z.restrict (RatFunc k)
    have hzw : w v = z := by
      apply Place.eq_of_finrank_lt_two_mul_ramificationIndex (m := 2) (hw v).symm
      · rw [hfin]
        decide
      · rw [← show re (w v) = (w v).ramificationIndex (RatFunc k) from rfl, hRe, hw v,
          ite_eq_left hmem]
      · rw [← show re z = z.ramificationIndex (RatFunc k) from rfl, hRe, ite_eq_left hmem]
    exact Finset.mem_map.mpr ⟨v, hmem, hzw⟩
  have hone (z : Place k F) (hz : z ∈ S) : m z = 1 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
    change (re (w v) : ℤ) - 1 = 1
    rw [hRe, hw v, ite_eq_left hv]
    decide
  have hsum : ∑ᶠ z : Place k F, m z = 4 := by
    rw [finsum_eq_sum_of_support_subset _ hsupport]
    calc
      ∑ z ∈ S, m z = ∑ _z ∈ S, (1 : ℤ) := Finset.sum_congr rfl hone
      _ = 4 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, S, Finset.card_map,
          card_cubicBranchPlaces hdeg hsep, Nat.cast_ofNat]
  have hRH := finsum_ramificationIndex_ratFunc_sub_one_eq_of_tame (K := k) (F := F)
    (fun z => Nat.cast_ne_zero.mpr (z.ramificationIndex_pos (F := RatFunc k)).ne')
  change ∑ᶠ z : Place k F, m z = _ at hRH
  rw [hsum, hfin] at hRH
  omega

end AlgebraicCurve
