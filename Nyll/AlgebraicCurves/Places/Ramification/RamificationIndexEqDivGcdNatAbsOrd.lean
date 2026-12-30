/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
public import Mathlib.Algebra.Polynomial.Eval.Defs

public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
import Nyll.AlgebraicCurves.Places.Ramification.PlaceFiberCenterEquivariance
import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexSmul
import Nyll.AlgebraicCurves.Places.Evaluation.SemilinearEvaluation

/-!
# The local degree of a radical extension

Let g be the gcd of the exponent and the order of the radicand. After removing
a power of a uniformizer, the (n/g)-th power of the generator is a unit with
g-th power in the base. The place stabilizer fixes this unit by evaluation,
so the orbit of the generator under that stabilizer has at most n/g elements.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_ramificationIndex_eq_div_gcd_natAbs_ord_of_isSplittingField_X_pow_sub_C

open _root_.AlgebraicCurve
open _root_.Polynomial

noncomputable section

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace KummerRam
open _root_.AlgebraicCurve

section Ord

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] (w : Place K L)

theorem ord_eq_zero_of_isUnit {f : L} (hf : f ∈ w.toValuationSubring)
    (hu : IsUnit (⟨f, hf⟩ : w.toValuationSubring)) : w.ord f = 0 := by
  exact w.ord_coe_unit hu.unit

theorem isUnit_of_ord_eq_zero {f : L} (hf0 : f ≠ 0) (hf : f ∈ w.toValuationSubring) (h : w.ord f =
  0) :
    IsUnit (⟨f, hf⟩ : w.toValuationSubring) := w.isUnit_mk_of_ord_eq_zero hf0 h

theorem ord_pos_of_mem_maximalIdeal {f : L} (hf0 : f ≠ 0) (hf : f ∈ w.toValuationSubring)
    (hm : (⟨f, hf⟩ : w.toValuationSubring) ∈ IsLocalRing.maximalIdeal w.toValuationSubring) : 0 <
      w.ord f := by
  exact ((w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos hf).mp hm).resolve_left hf0

theorem exists_ord_eq_one : ∃ π : L, π ≠ 0 ∧ w.ord π = 1 := by
  obtain ⟨t, ht⟩ := w.exists_ord_eq_one
  exact ⟨t, fun h => zero_ne_one (by simpa only [h, Place.ord_zero] using ht), ht⟩

end Ord

section Aut

variable {K : Type*} [Field K]
  {F : Type*} [Field F] [Algebra K F]
  {F' : Type*} [Field F'] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']

scoped instance placeAction : MulAction (F' ≃ₐ[F] F') (Place K F') := Place.galoisPlaceAction

theorem ord_smul_eq_of_smul_eq {σ : F' ≃ₐ[F] F'} {w : Place K F'} (h : σ • w = w) (f : F') :
    w.ord (σ f) = w.ord f := by
  calc
    _ = (σ • w).ord (σ f) := congrArg (fun v : Place K F' => v.ord (σ f)) h.symm
    _ = _ := Place.ord_smul (σ.restrictScalars K) w f

variable [Algebra.IsIntegral F F']

theorem restrict_smul (σ : F' ≃ₐ[F] F') (w : Place K F') :
    (σ • w).restrict F = w.restrict F := Place.restrict_ofAlgAut_smul σ w

omit [Algebra.IsIntegral F F'] in
theorem ramificationIndex_smul (σ : F' ≃ₐ[F] F') (w : Place K F') :
    (σ • w).ramificationIndex F = w.ramificationIndex F := by
  let i := IsScalarTower.toAlgHom K F F'
  exact Place.ramificationIndexAlong_smul i i (σ.restrictScalars K) (AlgEquiv.refl)
    (fun x => (σ.commutes x).symm) w

omit [Algebra.IsIntegral F F'] in
private theorem eval_fixed {σ : F' ≃ₐ[F] F'} {w : Place K F'} (fix : σ • w = w)
    (rat : w.IsRational) (x : F') : w.evalAt (σ x) = w.evalAt x := by
  let τ := SemilinearAut.ofAlgAut (σ.restrictScalars K)
  have same : τ • w = w := fix
  have rat' : (τ • w).IsRational := by rw [same]; exact rat
  have eq := Place.evalAt_smul_smul_eq_baseAut_evalAt τ w rat rat' x
  rw [same] at eq
  exact eq

omit [Algebra.IsIntegral F F'] in
theorem ord_sub_pos_of_smul_eq {σ : F' ≃ₐ[F] F'} {w : Place K F'} (h : σ • w = w)
    (hdeg : w.deg = 1) {z : F'} (hz0 : z ≠ 0) (hz : w.ord z = 0) (hne : z - σ z ≠ 0) :
    0 < w.ord (z - σ z) := by
  have rat := w.isRational_iff_deg_eq_one.mpr hdeg
  have src := w.mem_of_ord_nonneg hz0 hz.ge
  have dst : σ z ∈ w.toValuationSubring :=
    w.integral_iff_order.mpr ((ord_smul_eq_of_smul_eq h z).trans hz).ge
  apply (w.mem_maximalIdeal_iff_ord_pos hne (sub_mem src dst)).mp
  apply (w.regularEvaluation_eq_zero rat _).mp
  change w.evalAt (z - σ z) = 0
  rw [w.evalAt_sub_of_mem rat src dst, eval_fixed h rat z, sub_self]

end Aut

section Kummer

variable {K : Type*} [Field K] [IsAlgClosed K]
  {F : Type*} [Field F] [Algebra K F]
  {F' : Type*} [Field F'] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']

theorem exists_eq_algebraMap_of_pow_eq_one {x : F'} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) :
    ∃ ζ : K, algebraMap K F' ζ = x := by
  have alg : IsIntegral K x := IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one)
  exact minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible alg))

private theorem proportional {m : ℕ} (pos : 0 < m) {a y : F'} (nz : a ≠ 0)
    (same : y ^ m = a ^ m) : ∃ c : K, c ^ m = 1 ∧ y = algebraMap K F' c * a := by
  have torsion : (y / a) ^ m = 1 := by rw [div_pow, same, div_self (pow_ne_zero _ nz)]
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_pow_eq_one (K := K) pos torsion
  refine ⟨c, (algebraMap K F').injective ?_, ((eq_div_iff nz).mp hc).symm⟩
  rw [map_pow, hc, torsion, map_one]

variable (n : ℕ) (b : F) [FiniteDimensional F F'] [IsSplittingField F F' (X ^ n - C b)]

omit [FiniteDimensional F F'] in
include n b in
theorem exists_root (hn : 0 < n) : ∃ a : F', a ^ n = algebraMap F F' b := by
  have split := IsSplittingField.splits F' (X ^ n - C b : F[X])
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at split
  have degree : (X ^ n - C (algebraMap F F' b)).degree ≠ 0 := by
    rw [degree_X_pow_sub_C hn]
    exact_mod_cast hn.ne'
  simpa only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using
    split.exists_eval_eq_zero degree

omit [Algebra K F] [IsScalarTower K F F'] [FiniteDimensional F F'] [IsSplittingField F F' (X ^ n -
  C b)] in
theorem exists_apply_eq_mul (hn : 0 < n) (hb : b ≠ 0) {a : F'} (ha : a ^ n = algebraMap F F' b)
    (σ : F' ≃ₐ[F] F') : ∃ ζ : K, ζ ^ n = 1 ∧ σ a = algebraMap K F' ζ * a := by
  apply proportional hn
  · intro zero
    exact (map_ne_zero (algebraMap F F')).mpr hb (ha.symm.trans (by rw [zero, zero_pow hn.ne']))
  · rw [← map_pow, ha, σ.commutes]

omit [FiniteDimensional F F'] in
theorem algEquiv_eq_of_apply_root_eq (K : Type*) [Field K] [IsAlgClosed K] [Algebra K F] [Algebra K
  F']
    [IsScalarTower K F F'] (hn : 0 < n) (hb : b ≠ 0) {a : F'} (ha : a ^ n = algebraMap F F' b)
    {σ τ : F' ≃ₐ[F] F'} (h : σ a = τ a) : σ = τ := by
  have nz : a ≠ 0 := fun zero =>
    (map_ne_zero (algebraMap F F')).mpr hb (ha.symm.trans (by rw [zero, zero_pow hn.ne']))
  suffices σ.toAlgHom = τ.toAlgHom from AlgEquiv.ext (fun x => DFunLike.congr_fun this x)
  apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet F' (X ^ n - C b))
  intro y hy
  have power := (mem_rootSet.mp hy).2
  rw [map_sub, aeval_X_pow, aeval_C, sub_eq_zero, ← ha] at power
  obtain ⟨c, _, rfl⟩ := proportional (K := K) hn nz power
  change σ (algebraMap K F' c * a) = τ (algebraMap K F' c * a)
  rw [IsScalarTower.algebraMap_apply K F F', map_mul, map_mul, σ.commutes, τ.commutes, h]

end Kummer

section Main

variable {K : Type*} [Field K] [IsAlgClosed K]
  {F : Type*} [Field F] [Algebra K F]
  {F' : Type*} [Field F'] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [IsCurveOver K F']
  (n : ℕ) (b : F) [FiniteDimensional F F'] [IsSplittingField F F' (X ^ n - C b)]

private theorem index_lower_bound {n e : ℕ} (pos : 0 < n) {t : ℤ}
    (multiple : (n : ℤ) ∣ (e : ℤ) * t) : n / Nat.gcd n t.natAbs ∣ e := by
  let g := Nat.gcd n t.natAbs
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pos
  have cop : Nat.Coprime (n / g) (t.natAbs / g) := Nat.coprime_div_gcd_div_gcd gp
  apply cop.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left gp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr multiple

omit [IsCurveOver K F'] [FiniteDimensional F F'] in
private theorem fixed_unit {w : Place K F'} (rat : w.IsRational)
    {σ : F' ≃ₐ[F] F'} (fix : σ • w = w) {y : F'} (nz : y ≠ 0) (order : w.ord y = 0)
    {m : ℕ} (pos : 0 < m) (pow : σ y ^ m = y ^ m) : σ y = y := by
  obtain ⟨c, _, eq⟩ := proportional (K := K) pos nz pow
  have residue := eval_fixed fix rat y
  rw [eq, w.evalAt_mul rat (w.algebraMap_mem' c) (w.integral_iff_order.mpr order.ge),
    w.evalAt_algebraMap] at residue
  have one : c = 1 := mul_right_cancel₀ (w.evalAt_ne_zero rat nz order)
    (residue.trans (one_mul _).symm)
  rw [eq, one, map_one, one_mul]

include n b in
theorem main (hn : (n : K) ≠ 0) (hb : b ≠ 0) (hdeg : Module.finrank F F' = n) (w : Place K F') :
    w.ramificationIndex F = n / Nat.gcd n ((w.restrict F).ord b).natAbs := by
  classical
  have pos : 0 < n := hdeg ▸ Module.finrank_pos (R := F) (M := F')
  obtain ⟨a, ha⟩ := exists_root (F' := F') n b pos
  have anz : a ≠ 0 := fun zero =>
    (map_ne_zero (algebraMap F F')).mpr hb (ha.symm.trans (by rw [zero, zero_pow pos.ne']))
  let v := w.restrict F
  let g := Nat.gcd n (v.ord b).natAbs
  let d := n / g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pos
  have dg : d * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have dp : 0 < d := Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)) gp
  have lower : d ≤ w.ramificationIndex F := by
    apply Nat.le_of_dvd (w.ramificationIndex_pos (F := F))
    apply index_lower_bound pos
    exact ⟨w.ord a, by rw [← w.ord_restrict (F := F), ← ha, ← zpow_natCast, w.ord_zpow]⟩
  refine le_antisymm ?_ lower
  have tame : (n : F) ≠ 0 := by
    rw [← map_natCast (algebraMap K F)]
    exact (_root_.map_ne_zero _).mpr hn
  have : IsGalois F F' := IsGalois.of_separable_splitting_field
    (p := X ^ n - C b) (separable_X_pow_sub_C b tame hb)
  obtain ⟨π, pn, uniformizer⟩ := exists_ord_eq_one v
  obtain ⟨r, multiple⟩ : (g : ℤ) ∣ v.ord b :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  let u := π ^ (-r)
  have un : u ≠ 0 := zpow_ne_zero _ pn
  let y := a ^ d * algebraMap F F' u
  have yn : y ≠ 0 := mul_ne_zero (pow_ne_zero _ anz) ((_root_.map_ne_zero _).mpr un)
  have desc : y ^ g = algebraMap F F' (b * u ^ g) := by
    unfold y
    rw [mul_pow, ← pow_mul, dg, ha, map_mul, map_pow]
  have ord : w.ord y = 0 := by
    apply mul_left_cancel₀ (show (g : ℤ) ≠ 0 by exact_mod_cast gp.ne')
    rw [mul_zero, ← w.ord_zpow, zpow_natCast, desc, w.ord_restrict (F := F)]
    change _ * v.ord (b * u ^ g) = 0
    rw [v.ord_mul hb (pow_ne_zero _ un), ← zpow_natCast, v.ord_zpow, multiple,
      show v.ord u = -r by unfold u; rw [v.ord_zpow, uniformizer, mul_one],
      mul_neg, add_neg_cancel, mul_zero]
  have deg := IsCurveOver.deg_eq_one_of_isAlgClosed w
  let H := MulAction.stabilizer (F' ≃ₐ[F] F') w
  have invariant (σ : H) : σ.val a ^ d = a ^ d := by
    have fixed : σ.val y = y := fixed_unit (w.isRational_iff_deg_eq_one.mpr deg)
      (MulAction.mem_stabilizer_iff.mp σ.property) yn ord gp
      (by rw [← map_pow, desc, σ.val.commutes])
    unfold y at fixed
    rw [map_mul, map_pow, σ.val.commutes] at fixed
    exact mul_right_cancel₀ ((map_ne_zero (algebraMap F F')).mpr un) fixed
  let roots := Polynomial.nthRoots d (a ^ d)
  let image : H → roots.toFinset := fun σ =>
    ⟨σ.val a, Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots dp).mpr (invariant σ))⟩
  have inj : Function.Injective image := fun σ τ eq =>
    Subtype.ext (algEquiv_eq_of_apply_root_eq n b K pos hb ha (congrArg Subtype.val eq))
  calc
    w.ramificationIndex F = Nat.card H :=
      (Place.card_galois_stabilizer_eq_ramificationIndex_of_deg_eq_one (F := F) w deg).symm
    _ ≤ Nat.card roots.toFinset := Nat.card_le_card_of_injective image inj
    _ = roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ roots.card := Multiset.toFinset_card_le roots
    _ ≤ d := Polynomial.card_nthRoots d _

end Main

end AlgebraicCurve.KummerRam

end
end Place_ramificationIndex_eq_div_gcd_natAbs_ord_of_isSplittingField_X_pow_sub_C
end AlgebraicCurves.Places.Proofs

namespace AlgebraicCurve

open Polynomial

open _root_.AlgebraicCurves.Places.Proofs in
open Place_ramificationIndex_eq_div_gcd_natAbs_ord_of_isSplittingField_X_pow_sub_C in
open AlgebraicCurve.KummerRam in
theorem Place.ramificationIndex_eq_div_gcd_natAbs_ord_of_isSplittingField_X_pow_sub_C
    {K : Type*} [Field K] [IsAlgClosed K]
    {F : Type*} [Field F] [Algebra K F]
    {F' : Type*} [Field F'] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [IsCurveOver K F']
    (n : ℕ) (hn : (n : K) ≠ 0) (b : F) (hb : b ≠ 0)
    [FiniteDimensional F F'] [IsSplittingField F F' (X ^ n - C b)]
    (hdeg : Module.finrank F F' = n)
    (w : Place K F') :
    w.ramificationIndex F = n / Nat.gcd n ((w.restrict F).ord b).natAbs :=
  main n b hn hb hdeg w

end AlgebraicCurve
end ProofImplementation
