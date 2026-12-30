/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
import Nyll.AlgebraicCurves.Places.Differentials.CanonicalLocalResidueDataKResDifferentialCoeffDMulInvEqOne
import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd
import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-! # Higher poles and change of parameter

A Laurent polynomial determines the residue up to an integral error. For a
principal unit we compute the contribution of each elementary factor recursively.
Frobenius then reduces the pole index until exactness applies.
-/

@[expose] public section

open AlgebraicCurve KaehlerDifferential
open AlgebraicCurves.Places.Proofs.LocalResidueSimplePole.AlgebraicCurve.T1ResInv
open AlgebraicCurves.Places.Proofs
open Place_mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord.AlgebraicCurve.Place

namespace AlgebraicCurves.Places.Proofs.LocalResidueHigherPole

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private def slope (v : Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]] :
    Derivation K F F := v.parameterEquiv.symm.toLinearMap.compDer (D K F)

private theorem slope_parameter (v : Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]] :
    slope v v.uniformizer = 1 := v.differentialCoeff_dCoord

private theorem divide_parameter (v : Place K F) {g : F} (hg : g = 0 ∨ 1 ≤ v.ord g) :
    g * v.uniformizer⁻¹ ∈ v.toValuationSubring := by
  by_cases h : g = 0
  · rw [h, zero_mul]
    exact zero_mem _
  rw [v.integral_iff_order, v.ord_mul h (inv_ne_zero v.uniformizer_ne_zero),
    v.ord_inv, v.ord_uniformizer]
  have := hg.resolve_left h
  omega

namespace AlgebraicCurve

theorem D_pow_succ_inv (f : F) (m : ℕ) :
    KaehlerDifferential.D K F ((f ^ (m + 1))⁻¹)
      = (-((m + 1 : ℕ) : F) * (f ^ (m + 2))⁻¹) • KaehlerDifferential.D K F f := by
  rw [← zpow_natCast, ← zpow_neg, Derivation.leibniz_zpow,
    ← Int.cast_smul_eq_zsmul F, smul_smul, Int.cast_neg, Int.cast_natCast,
    show -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast]

theorem exists_residue_lift_decomp
    (v : Place K F)
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    {r : F} (hr : r ∈ v.toValuationSubring) :
    ∃ (d : K) (r' : F), r' ∈ v.toValuationSubring ∧
      r = algebraMap K F d + v.uniformizer * r' := by
  obtain ⟨d, valD, _⟩ := v.exists_hasValue_of_surjective hsurj hr
  have order := (v.hasValue_iff_vanishesAt_sub _ _).mp valD
  refine ⟨d, _, divide_parameter v (v.vanishes_iff_cutoff.mp order), ?_⟩
  rw [mul_comm v.uniformizer, mul_assoc, inv_mul_cancel₀ v.uniformizer_ne_zero,
    mul_one, add_comm, sub_add_cancel]

end AlgebraicCurve

namespace ModularCurve.MilneAvAg9bRd15UnitNormalFormLaurentSeed

theorem eq_zero_or_one_le_ord_of_residue_eq_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)
    {g : F} (hg : g ∈ v.toValuationSubring)
    (h0 : IsLocalRing.residue _ (⟨g, hg⟩ : v.toValuationSubring) = 0) :
    g = 0 ∨ 1 ≤ v.ord g := by
  apply v.vanishes_iff_cutoff.mp
  exact ⟨hg, (IsLocalRing.residue_eq_zero_iff _).mp h0⟩

theorem exists_unit_normal_form_of_surj
    {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    {w : F} (hw0 : w ≠ 0) (hw : v.ord w = 0) :
    ∃ (c : K) (s : F), c ≠ 0 ∧ (s = 0 ∨ 1 ≤ v.ord s) ∧
      w = algebraMap K F c * (1 + s) := by
  obtain ⟨mem, unit⟩ := v.exists_isUnit_of_ord_eq_zero hw0 hw
  obtain ⟨a, value, nz⟩ := v.exists_hasValue_of_surjective hsurj mem
  have ha := nz unit
  have one := ((v.hasValue_algebraMap a).inv ha).mul value
  rw [inv_mul_cancel₀ ha, v.hasValue_iff_vanishesAt_sub, map_one] at one
  refine ⟨a, _, ha, v.vanishes_iff_cutoff.mp one, ?_⟩
  rw [add_comm, sub_add_cancel, mul_inv_cancel_left₀ ((v.hasValue_algebraMap a).ne_zero ha)]

theorem exists_K_truncation_of_mem_poleSubmodule
    {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (n : ℕ) {f : F} (hf : f ∈ v.poleSubmodule n) :
    ∃ c : ℕ → K,
      f - ∑ j ∈ Finset.range n, algebraMap K F (c j) * (v.uniformizer ^ (j + 1))⁻¹
        ∈ v.toValuationSubring := by
  induction n generalizing f with
  | zero =>
    refine ⟨0, ?_⟩
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, v.mem_poleSubmodule,
      pow_zero, one_mul] using hf
  | succ n ih =>
    obtain ⟨d, r, hr, dec⟩ := AlgebraicCurve.exists_residue_lift_decomp v hsurj
      ((v.mem_poleSubmodule).mp hf)
    let b := algebraMap K F d * (v.uniformizer ^ (n + 1))⁻¹
    have small : f - b ∈ v.poleSubmodule n := by
      have eq : v.uniformizer ^ n * (f - b) = r := by
        apply mul_left_cancel₀ v.uniformizer_ne_zero
        unfold b
        rw [← mul_assoc, ← pow_succ', mul_sub, dec,
          mul_left_comm _ (algebraMap K F d), mul_inv_cancel₀ (v.uniformizer_pow_ne_zero _),
          mul_one, add_sub_cancel_left]
      exact v.mem_poleSubmodule.mpr (eq.symm ▸ hr)
    obtain ⟨c, hc⟩ := ih small
    refine ⟨Function.update c n d, ?_⟩
    have same : ∑ j ∈ Finset.range n,
        algebraMap K F (Function.update c n d j) * (v.uniformizer ^ (j + 1))⁻¹ =
        ∑ j ∈ Finset.range n, algebraMap K F (c j) * (v.uniformizer ^ (j + 1))⁻¹ :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_range.mp hj).ne]
    rw [Finset.sum_range_succ, Function.update_self, same,
      add_comm _ (algebraMap K F d * (v.uniformizer ^ (n + 1))⁻¹), ← sub_sub]
    exact hc

theorem differentialCoeff_D_unit_mul_uniformizer
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]] (w : F) :
    v.differentialCoeff (KaehlerDifferential.D K F (w * v.uniformizer))
      = w + v.uniformizer * v.differentialCoeff (KaehlerDifferential.D K F w) := by
  change slope v (w * v.uniformizer) = w + v.uniformizer * slope v w
  rw [Derivation.leibniz, slope_parameter, smul_eq_mul, smul_eq_mul, mul_one]

end ModularCurve.MilneAvAg9bRd15UnitNormalFormLaurentSeed

open ModularCurve.MilneAvAg9bRd15UnitNormalFormLaurentSeed

namespace AlgebraicCurve.Place

variable (v : Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]

theorem CanonicalLocalResidueDataK.res_differentialCoeff_D_of_mem_poleSubmodule
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (R : v.CanonicalLocalResidueDataK) (N : ℕ) {g : F} (hg : g ∈ v.poleSubmodule N) :
    R.res (v.differentialCoeff (KaehlerDifferential.D K F g)) = 0 := by
  obtain ⟨c, hc⟩ := exists_K_truncation_of_mem_poleSubmodule v hsurj N hg
  have zero := R.res_of_mem _ (hint _ hc)
  change R.res (slope v (g - _)) = 0 at zero
  rw [map_sub, map_sub, sub_eq_zero, map_sum, map_sum] at zero
  refine zero.trans (Finset.sum_eq_zero fun i _ => ?_)
  change R.res (v.differentialCoeff (D K F (algebraMap K F (c i) * _))) = 0
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    D_pow_succ_inv, v.differentialCoeff_smul, v.differentialCoeff_smul,
    show v.differentialCoeff (D K F v.uniformizer) = 1 from slope_parameter v, mul_one,
    ← map_natCast (algebraMap K F) (i + 1), ← map_neg,
    ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul,
    R.res_higherPoleMonomial (i + 1) (by omega), smul_zero, smul_zero]

theorem CanonicalLocalResidueDataK.res_differentialCoeff_D_of_surj
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (R : v.CanonicalLocalResidueDataK) (g : F) :
    R.res (v.differentialCoeff (KaehlerDifferential.D K F g)) = 0 := by
  exact (v.exists_mem_poleSubmodule g).elim fun n h =>
    CanonicalLocalResidueDataK.res_differentialCoeff_D_of_mem_poleSubmodule v hsurj hint R n h

end AlgebraicCurve.Place

namespace ModularCurve.MilneAvAg9bRd13T2CoordIndepChar3

theorem res_differentialCoeff_D_mul_pow_inv_of_surj_of_natCast_ne_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (R : v.CanonicalLocalResidueDataK) (π' : F) {n : ℕ} (hn : 1 ≤ n)
    (hnK : (n : K) ≠ 0) :
    R.res (v.differentialCoeff (KaehlerDifferential.D K F π') * ((π') ^ (n + 1))⁻¹) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have h := AlgebraicCurve.Place.CanonicalLocalResidueDataK.res_differentialCoeff_D_of_surj
      v hsurj hint R ((π' ^ (m + 1))⁻¹)
    rw [AlgebraicCurve.D_pow_succ_inv, v.differentialCoeff_smul, mul_assoc,
      mul_comm ((π' ^ (m + 2))⁻¹), ← map_natCast (algebraMap K F) (m + 1), ← map_neg,
      ← Algebra.smul_def, map_smul, smul_eq_zero] at h
    exact h.resolve_left (neg_ne_zero.mpr hnK)

end ModularCurve.MilneAvAg9bRd13T2CoordIndepChar3

namespace ModularCurve.MilneAvAg9bRd14CubeRowCartierSliceStart

theorem res_uniformizer_zpow_eq_zero_of_ne_neg_one
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (R : v.CanonicalLocalResidueDataK)
    {j : ℤ} (hj : j ≠ -1) :
    R.res (v.uniformizer ^ j) = 0 := by
  cases j with
  | ofNat m =>
    rw [show Int.ofNat m = (m : ℤ) from rfl, zpow_natCast]
    exact R.res_of_mem _ (pow_mem v.uniformizer_mem m)
  | negSucc m =>
    rw [zpow_negSucc]
    exact R.res_higherPoleMonomial m (by omega)

end ModularCurve.MilneAvAg9bRd14CubeRowCartierSliceStart

open ModularCurve.MilneAvAg9bRd13T2CoordIndepChar3
open ModularCurve.MilneAvAg9bRd14CubeRowCartierSliceStart

namespace AlgebraicCurve

theorem gate_canonicalLocalResidueDataK_uniformizer_inv {K F : Type*} [Field K] [Field F] [Algebra
  K F]
    (v : Place K F) (R : v.CanonicalLocalResidueDataK) : R.res v.uniformizer⁻¹ = 1 := by
  exact res_uniformizer_inv v R

theorem uniformizer_pow_mul_mem_cases
    (v : Place K F)
    {σ : F} (hσ : σ ∈ v.toValuationSubring) {k : ℕ} (hk : 1 ≤ k) :
    v.uniformizer ^ k * σ = 0 ∨ 1 ≤ v.ord (v.uniformizer ^ k * σ) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have nz := right_ne_zero_of_mul h
  rw [v.ord_mul (v.uniformizer_pow_ne_zero k) nz, v.ord_uniformizer_pow]
  exact le_add_of_le_of_nonneg (by exact_mod_cast hk) (v.ord_nonneg_of_mem hσ)

private theorem principal_value (v : Place K F) {g : F} (hg : g = 0 ∨ 1 ≤ v.ord g) :
    v.HasValue (1 + g) 1 := by
  rw [v.hasValue_iff_vanishesAt_sub, map_one, add_sub_cancel_left]
  exact v.vanishes_iff_cutoff.mpr hg

theorem one_add_ne_zero
    (v : Place K F)
    {g : F} (hg : g = 0 ∨ 1 ≤ v.ord g) :
    (1 : F) + g ≠ 0 := by
  exact (principal_value v hg).ne_zero one_ne_zero

theorem ord_one_add_eq_zero
    (v : Place K F)
    {g : F} (hg : g = 0 ∨ 1 ≤ v.ord g) :
    v.ord ((1 : F) + g) = 0 := by
  exact (principal_value v hg).ord_eq_zero one_ne_zero

theorem one_add_inv_mem
    (v : Place K F)
    {g : F} (hg : g = 0 ∨ 1 ≤ v.ord g) :
    ((1 : F) + g)⁻¹ ∈ v.toValuationSubring := by
  exact ((principal_value v hg).inv one_ne_zero).mem

theorem logDeriv_mul
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    {w₁ w₂ : F} (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0) :
    v.differentialCoeff (KaehlerDifferential.D K F (w₁ * w₂))
        * (w₁ * w₂)⁻¹
      = v.differentialCoeff (KaehlerDifferential.D K F w₁) * w₁⁻¹
        + v.differentialCoeff (KaehlerDifferential.D K F w₂)
            * w₂⁻¹ := by
  simpa only [one_mul, div_eq_mul_inv] using!
    mul_derivation_mul_div_mul (slope v) 1 h1 h2

theorem logDeriv_mem
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    {w : F} (hw0 : w ≠ 0) (hword : v.ord w = 0) :
    v.differentialCoeff (KaehlerDifferential.D K F w) * w⁻¹
      ∈ v.toValuationSubring := by
  obtain ⟨mem, _⟩ := v.exists_isUnit_of_ord_eq_zero hw0 hword
  apply mul_mem (hint _ mem)
  rw [v.integral_iff_order, v.ord_inv, hword, neg_zero]

theorem differentialCoeff_D_one_add_pow_mul
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]] (σ : F) (k : ℕ) :
    v.differentialCoeff (KaehlerDifferential.D K F
        ((1 : F) + v.uniformizer ^ k * σ))
      = v.uniformizer ^ k
          * v.differentialCoeff (KaehlerDifferential.D K F σ)
        + σ * (((k : ℕ) : F) * v.uniformizer ^ (k - 1)) := by
  change slope v (1 + v.uniformizer ^ k * σ) =
    v.uniformizer ^ k * slope v σ + σ * ((k : F) * v.uniformizer ^ (k - 1))
  simp only [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz,
    Derivation.leibniz_pow, slope_parameter, smul_eq_mul, nsmul_eq_mul, mul_one]

theorem differentialCoeff_D_one_add_algebraMap_mul_pow
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]] (a : K) (k : ℕ) :
    v.differentialCoeff (KaehlerDifferential.D K F
        ((1 : F)
          + algebraMap K F a * v.uniformizer ^ k))
      = algebraMap K F a
        * (((k : ℕ) : F) * v.uniformizer ^ (k - 1)) := by
  rw [mul_comm (algebraMap K F a), differentialCoeff_D_one_add_pow_mul,
    Derivation.map_algebraMap, v.differentialCoeff_zero, mul_zero, zero_add]

private theorem elementary_small (v : Place K F) (a : K) {k : ℕ} (hk : 1 ≤ k) :
    algebraMap K F a * v.uniformizer ^ k = 0 ∨
      1 ≤ v.ord (algebraMap K F a * v.uniformizer ^ k) := by
  rw [mul_comm]
  exact uniformizer_pow_mul_mem_cases v (v.algebraMap_mem' a) hk

theorem exists_elementary_peel
    (v : Place K F)
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    {k : ℕ} (hk : 1 ≤ k) {σ : F} (hσ : σ ∈ v.toValuationSubring) :
    ∃ (a : K) (τ : F), τ ∈ v.toValuationSubring ∧
      (1 : F) + v.uniformizer ^ k * σ
        = ((1 : F)
              + algebraMap K F a * v.uniformizer ^ k)
          * ((1 : F) + v.uniformizer ^ (k + 1) * τ) := by
  obtain ⟨a, r, hr, rfl⟩ := exists_residue_lift_decomp v hsurj hσ
  have small := elementary_small v a hk
  refine ⟨a, _, mul_mem (one_add_inv_mem v small) hr, ?_⟩
  rw [mul_add (1 + _), mul_one, mul_left_comm (1 + _),
    mul_inv_cancel_left₀ (one_add_ne_zero v small), pow_succ]
  ring

theorem exists_laurent_expansion_one
    (v : Place K F)
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (f : F) :
    ∃ (s : Finset ℤ) (c : ℤ → K) (r : F),
      r ∈ v.toValuationSubring ∧
      f = (∑ j ∈ s, c j • v.uniformizer ^ j) + v.uniformizer * r := by
  obtain ⟨N, hN⟩ := v.exists_mem_poleSubmodule (f * v.uniformizer⁻¹)
  obtain ⟨c, hc⟩ := exists_K_truncation_of_mem_poleSubmodule v hsurj N hN
  let e : ℕ ↪ ℤ := ⟨fun j => -(j : ℤ), fun i j h => Int.ofNat_injective (neg_injective h)⟩
  refine ⟨(Finset.range N).map e, fun i => c (-i).toNat, _, hc, ?_⟩
  rw [Finset.sum_map, mul_sub, Finset.mul_sum, mul_left_comm v.uniformizer f,
    mul_inv_cancel₀ v.uniformizer_ne_zero, mul_one]
  have term (j : ℕ) : c (-(e j)).toNat • v.uniformizer ^ (e j) =
      v.uniformizer * (algebraMap K F (c j) * (v.uniformizer ^ (j + 1))⁻¹) := by
    change c (-(-(j : ℤ))).toNat • v.uniformizer ^ (-(j : ℤ)) = _
    rw [neg_neg, Int.toNat_natCast, Algebra.smul_def, zpow_neg, zpow_natCast,
      pow_succ, mul_inv, mul_left_comm v.uniformizer, mul_left_comm v.uniformizer,
      mul_inv_cancel₀ v.uniformizer_ne_zero, mul_one]
  have terms : (∑ j ∈ Finset.range N, c (-(e j)).toNat • v.uniformizer ^ (e j)) =
      ∑ j ∈ Finset.range N,
        v.uniformizer * (algebraMap K F (c j) * (v.uniformizer ^ (j + 1))⁻¹) :=
    Finset.sum_congr rfl fun j _ => term j
  rw [terms, add_comm, sub_add_cancel]

private theorem ratio_mem (v : Place K F) {q k : ℕ} (h : q ≤ k) :
    v.uniformizer ^ k * (v.uniformizer ^ q)⁻¹ ∈ v.toValuationSubring := by
  rw [v.integral_iff_order, v.ord_mul (v.uniformizer_pow_ne_zero _)
    (inv_ne_zero (v.uniformizer_pow_ne_zero _)), v.ord_inv, v.ord_uniformizer_pow,
    v.ord_uniformizer_pow]
  omega

theorem residue_geometric_series_term
    (v : Place K F) (R : v.CanonicalLocalResidueDataK)
    (a : K) {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    R.res (algebraMap K F a * v.uniformizer ^ (k - 1)
        * ((1 : F)
            + algebraMap K F a * v.uniformizer ^ k)⁻¹
        * (v.uniformizer ^ q)⁻¹)
      = if k ∣ q
        then algebraMap K v.ResidueField (a * (-a) ^ (q / k - 1))
        else 0 := by
  let t := v.uniformizer
  let b := algebraMap K F a
  let u := 1 + b * t ^ k
  let G (i : ℕ) := b * t ^ (k - 1) * u⁻¹ * (t ^ i)⁻¹
  have hu : u ≠ 0 := one_add_ne_zero v (elementary_small v a hk)
  have low (i : ℕ) (hi : i < k) : R.res (G i) = 0 := by
    have mem := mul_mem (mul_mem (v.algebraMap_mem' a)
      (one_add_inv_mem v (elementary_small v a hk)))
      (ratio_mem v (show i ≤ k - 1 by omega))
    apply R.res_of_mem
    unfold G u b t
    convert mem using 1
    ring
  have step (i : ℕ) : R.res (G (i + k)) =
      a • (R.res (t ^ (i + 1))⁻¹ - R.res (G i)) := by
    rw [← map_sub, ← map_smul]
    apply congrArg R.res
    unfold G
    rw [Algebra.smul_def, pow_add, pow_succ]
    have ht : t ≠ 0 := v.uniformizer_ne_zero
    have cancel : t ^ (k - 1) = t ^ k * t⁻¹ := by
      apply mul_right_cancel₀ ht
      rw [mul_assoc, inv_mul_cancel₀ ht, mul_one, ← pow_succ, Nat.sub_add_cancel hk]
    rw [cancel, mul_inv (t ^ i) (t ^ k), mul_inv (t ^ i) t]
    have h := inv_mul_cancel₀ hu
    unfold u at h ⊢
    unfold b at h ⊢
    linear_combination
      (algebraMap K F a * t⁻¹ * (t ^ i)⁻¹) * h +
      (algebraMap K F a * t⁻¹ * (t ^ i)⁻¹ * (1 + algebraMap K F a * t ^ k)⁻¹) *
        mul_inv_cancel₀ (pow_ne_zero k ht)
  change R.res (G q) = _
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    by_cases h : q < k
    · rw [low _ h, ite_eq_right (fun d => h.not_ge (Nat.le_of_dvd hq d))]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [Nat.add_comm k m, step, Nat.add_div_right _ hk,
      Nat.add_sub_cancel]
    simp only [Nat.dvd_add_self_right]
    cases m with
    | zero =>
      rw [low 0 hk, sub_zero, zero_add, pow_one, gate_canonicalLocalResidueDataK_uniformizer_inv,
        ite_eq_left (dvd_zero _), Nat.zero_div, pow_zero, mul_one, Algebra.smul_def, mul_one]
    | succ m =>
      rw [R.res_higherPoleMonomial (m + 1) (by omega),
        ih (m + 1) (by omega) (by omega)]
      by_cases d : k ∣ m + 1
      · rw [ite_eq_left d, ite_eq_left d, zero_sub]
        have pos := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) d) hk
        have powers : (-a) ^ ((m + 1) / k) =
              (-a) ^ ((m + 1) / k - 1) * (-a) := by
            rw [← pow_succ, Nat.sub_add_cancel pos]
        rw [powers, Algebra.smul_def, ← map_neg, ← map_mul]
        apply congrArg (algebraMap K v.ResidueField)
        ring
      · rw [ite_eq_right d, ite_eq_right d, sub_zero, smul_zero]

theorem res_logDeriv_elementary
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    (R : v.CanonicalLocalResidueDataK) (a : K) {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    R.res (v.differentialCoeff (KaehlerDifferential.D K F
          ((1 : F)
            + algebraMap K F a * v.uniformizer ^ k))
        * ((1 : F)
            + algebraMap K F a * v.uniformizer ^ k)⁻¹
        * (v.uniformizer ^ q)⁻¹)
      = ((k : ℕ) : K) • (if k ∣ q
          then algebraMap K v.ResidueField (a * (-a) ^ (q / k - 1))
          else 0) := by
  rw [← residue_geometric_series_term v R a hk hq, ← map_smul,
    differentialCoeff_D_one_add_algebraMap_mul_pow, Algebra.smul_def, map_natCast]
  apply congrArg R.res
  ring

theorem residue_logDerivative_eq_zero_of_high_order
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (R : v.CanonicalLocalResidueDataK)
    {σ : F} (hσ : σ ∈ v.toValuationSubring)
    {k q : ℕ} (hbig : q + 1 ≤ k) :
    R.res (v.differentialCoeff (KaehlerDifferential.D K F
          ((1 : F) + v.uniformizer ^ k * σ))
        * ((1 : F) + v.uniformizer ^ k * σ)⁻¹
        * (v.uniformizer ^ q)⁻¹) = 0 := by
  have first := mul_mem (ratio_mem v (show q ≤ k by omega)) (hint _ hσ)
  have second := mul_mem (mul_mem hσ (v.integral_iff_order.mpr (v.ord_natCast k).ge))
    (ratio_mem v (show q ≤ k - 1 by omega))
  have inv := one_add_inv_mem v (uniformizer_pow_mul_mem_cases v hσ (show 1 ≤ k by omega))
  rw [differentialCoeff_D_one_add_pow_mul]
  apply R.res_of_mem
  convert mul_mem (add_mem first second) inv using 1
  ring

theorem differential_integrand_eq_power_mul_logDerivative
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    {w : F} (hw0 : w ≠ 0) (k : ℕ) :
    v.differentialCoeff (KaehlerDifferential.D K F
        (w * v.uniformizer))
        * ((w * v.uniformizer) ^ (k + 1))⁻¹
      = (w ^ k * v.uniformizer ^ k)⁻¹
        * ((v.uniformizer)⁻¹
            + v.differentialCoeff (KaehlerDifferential.D K F w)
                * w⁻¹) := by
  rw [pow_succ, mul_inv, ← mul_pow, mul_left_comm,
    logDeriv_mul v hw0 v.uniformizer_ne_zero,
    show v.differentialCoeff (D K F v.uniformizer) = 1 from slope_parameter v, one_mul,
    add_comm]

section CharPCartier

variable {p : ℕ} [hp : Fact p.Prime] [hKp : CharP K p]

private theorem geometric_frobenius (a : K) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (k : K) * (if k ∣ p * n then a * (-a) ^ (p * n / k - 1) else 0) =
      frobenius K p ((k : K) * (if k ∣ n then a * (-a) ^ (n / k - 1) else 0)) := by
  rw [map_mul, map_natCast]
  by_cases divides : p ∣ k
  · rw [(CharP.cast_eq_zero_iff K p k).mpr divides, zero_mul, zero_mul]
  simp only [(hp.out.coprime_iff_not_dvd.mpr divides).symm.dvd_mul_left]
  by_cases h : k ∣ n
  · rw [ite_eq_left h, ite_eq_left h]
    have pos := Nat.div_pos (Nat.le_of_dvd hn h) hk
    have formula (m : ℕ) (hm : 0 < m) : a * (-a) ^ (m - 1) = -((-a) ^ m) := by
        calc
          _ = -((-a) ^ (m - 1) * (-a)) := by ring
          _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [Nat.mul_div_assoc p h, formula _ (Nat.mul_pos hp.out.pos pos), formula _ pos,
        map_neg, frobenius_def, ← pow_mul, Nat.mul_comm p]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem res_logDeriv_elementary_cartier
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    (R : v.CanonicalLocalResidueDataK) (a : K) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    R.res (v.differentialCoeff (KaehlerDifferential.D K F
          ((1 : F)
            + algebraMap K F a * v.uniformizer ^ k))
        * ((1 : F)
            + algebraMap K F a * v.uniformizer ^ k)⁻¹
        * (v.uniformizer ^ (p * n))⁻¹)
      = (R.res (v.differentialCoeff (KaehlerDifferential.D K F
          ((1 : F)
            + algebraMap K F a * v.uniformizer ^ k))
        * ((1 : F)
            + algebraMap K F a * v.uniformizer ^ k)⁻¹
        * (v.uniformizer ^ n)⁻¹)) ^ p := by
  have h := congrArg (algebraMap K v.ResidueField) (geometric_frobenius (p := p) a hk hn)
  rw [res_logDeriv_elementary v R a hk (Nat.mul_pos hp.out.pos hn),
    res_logDeriv_elementary v R a hk hn]
  simpa only [frobenius_def, map_pow, map_mul, apply_ite (algebraMap K v.ResidueField),
    map_zero, Algebra.smul_def, mul_pow] using h

theorem res_logDeriv_principalUnit_cartier_aux
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (R : v.CanonicalLocalResidueDataK) {n : ℕ} (hn : 1 ≤ n) :
    ∀ d k : ℕ, 1 ≤ k → p * n + 1 ≤ k + d →
      ∀ σ : F, σ ∈ v.toValuationSubring →
        R.res (v.differentialCoeff (KaehlerDifferential.D K F
              ((1 : F) + v.uniformizer ^ k * σ))
            * ((1 : F) + v.uniformizer ^ k * σ)⁻¹
            * (v.uniformizer ^ (p * n))⁻¹)
          = (R.res (v.differentialCoeff (KaehlerDifferential.D K F
              ((1 : F) + v.uniformizer ^ k * σ))
            * ((1 : F) + v.uniformizer ^ k * σ)⁻¹
            * (v.uniformizer ^ n)⁻¹)) ^ p := by
  have : CharP v.ResidueField p :=
    charP_of_injective_ringHom (algebraMap K v.ResidueField).injective p
  intro d k hk bound σ mem
  induction d generalizing k σ with
  | zero =>
    have le := Nat.le_mul_of_pos_left n hp.out.pos
    rw [residue_logDerivative_eq_zero_of_high_order v hint R mem (show p * n + 1 ≤ k by omega),
      residue_logDerivative_eq_zero_of_high_order v hint R mem (show n + 1 ≤ k by omega)]
    exact (zero_pow hp.out.ne_zero).symm
  | succ d ih =>
    obtain ⟨a, r, hr, eq⟩ := exists_elementary_peel v hsurj hk mem
    have left := one_add_ne_zero v (elementary_small v a hk)
    have right := one_add_ne_zero v (uniformizer_pow_mul_mem_cases v hr
      (show 1 ≤ k + 1 by omega))
    rw [eq, logDeriv_mul v left right, add_mul, add_mul, map_add R.res, map_add R.res, add_pow_char]
    exact congrArg₂ (· + ·) (res_logDeriv_elementary_cartier v R a hk hn)
      (ih (k + 1) (by omega) (by omega) r hr)

theorem res_zpow_mul_logDeriv_cartier
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (R : v.CanonicalLocalResidueDataK)
    {w : F} (hw0 : w ≠ 0) (hword : v.ord w = 0) (j : ℤ) :
    R.res (v.uniformizer ^ ((p : ℤ) * j)
        * (v.differentialCoeff (KaehlerDifferential.D K F w)
            * w⁻¹))
      = (R.res (v.uniformizer ^ j
        * (v.differentialCoeff (KaehlerDifferential.D K F w)
            * w⁻¹))) ^ p := by
  cases j with
  | ofNat n =>
    have mem := logDeriv_mem v hint hw0 hword
    rw [show Int.ofNat n = (n : ℤ) from rfl, ← Int.natCast_mul, zpow_natCast, zpow_natCast,
      R.res_of_mem _ (mul_mem (pow_mem v.uniformizer_mem _) mem),
      R.res_of_mem _ (mul_mem (pow_mem v.uniformizer_mem _) mem), zero_pow hp.out.ne_zero]
  | negSucc m =>
    obtain ⟨a, s, ha, hs, rfl⟩ := exists_unit_normal_form_of_surj v hsurj hw0 hword
    have identity := res_logDeriv_principalUnit_cartier_aux (p := p) v hint hsurj R
      (show 1 ≤ m + 1 by omega) (p * (m + 1)) 1 le_rfl (by omega) _ (divide_parameter v hs)
    rw [pow_one, mul_comm v.uniformizer, mul_assoc s,
      inv_mul_cancel₀ v.uniformizer_ne_zero, mul_one] at identity
    rw [logDeriv_mul v ((v.hasValue_algebraMap a).ne_zero ha) (one_add_ne_zero v hs),
      Derivation.map_algebraMap, v.differentialCoeff_zero, zero_mul, zero_add,
      show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega, mul_neg,
      ← Int.natCast_mul, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      mul_comm ((v.uniformizer ^ (p * (m + 1)))⁻¹), mul_comm ((v.uniformizer ^ (m + 1))⁻¹)]
    exact identity

theorem res_pow_mul_dlog_unit
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (R : v.CanonicalLocalResidueDataK)
    {w : F} (hw0 : w ≠ 0) (hword : v.ord w = 0) (f : F) :
    R.res (f ^ p * ((v.uniformizer)⁻¹
        + v.differentialCoeff (KaehlerDifferential.D K F w)
            * w⁻¹))
      = (R.res (f * ((v.uniformizer)⁻¹
        + v.differentialCoeff (KaehlerDifferential.D K F w)
            * w⁻¹))) ^ p := by
  have : CharP v.ResidueField p :=
    charP_of_injective_ringHom (algebraMap K v.ResidueField).injective p
  have : CharP F p := charP_of_injective_ringHom (algebraMap K F).injective p
  let l := v.differentialCoeff (D K F w) * w⁻¹
  let B (x : F) := R.res (x * (v.uniformizer⁻¹ + l))
  let Good (x : F) := B (x ^ p) = B x ^ p
  have plus (x y : F) (hx : Good x) (hy : Good y) : Good (x + y) := by
    have linear (a b : F) : B (a + b) = B a + B b := by
      unfold B
      rw [add_mul, map_add]
    unfold Good at hx hy ⊢
    rw [add_pow_char, linear, linear, add_pow_char, hx, hy]
  have integral (x : F) (hx : x ∈ v.toValuationSubring) : Good x := by
    have eval (y : F) (hy : y ∈ v.toValuationSubring) :
        B y = IsLocalRing.residue _ (⟨y, hy⟩ : v.toValuationSubring) := by
      have eq : v.uniformizer * (y * v.uniformizer⁻¹) = y := by
        rw [mul_left_comm, mul_inv_cancel₀ v.uniformizer_ne_zero, mul_one]
      have mem : v.uniformizer * (y * v.uniformizer⁻¹) ∈ v.toValuationSubring := eq.symm ▸ hy
      unfold B
      rw [mul_add, map_add, R.res_of_mem _ (mul_mem hy (logDeriv_mem v hint hw0 hword)),
        add_zero, R.res_simplePole _ mem]
      exact congrArg (IsLocalRing.residue _) (Subtype.ext eq)
    unfold Good
    rw [eval _ (pow_mem hx _), eval x hx]
    exact (map_pow (IsLocalRing.residue _) (⟨x, hx⟩ : v.toValuationSubring) p).symm
  have monomial (j : ℕ) (a : K) : Good (algebraMap K F a * (v.uniformizer ^ (j + 1))⁻¹) := by
    have atPole (i : ℕ) (hi : 0 < i) (b : K) :
        B (algebraMap K F b * (v.uniformizer ^ i)⁻¹) =
          algebraMap K v.ResidueField b * R.res ((v.uniformizer ^ i)⁻¹ * l) := by
      unfold B
      rw [mul_assoc, ← Algebra.smul_def, map_smul, mul_add, map_add, ← mul_inv,
        ← pow_succ, R.res_higherPoleMonomial i hi, zero_add, Algebra.smul_def]
    have cartier := res_zpow_mul_logDeriv_cartier (p := p) v hint hsurj R hw0 hword
      (-((j + 1 : ℕ) : ℤ))
    rw [mul_neg, ← Int.natCast_mul, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at cartier
    unfold Good
    rw [mul_pow, ← map_pow, inv_pow, ← pow_mul, Nat.mul_comm (j + 1) p,
      atPole _ (Nat.mul_pos hp.out.pos (Nat.succ_pos j)), atPole _ (Nat.succ_pos j),
      mul_pow, map_pow, cartier]
  obtain ⟨n, hn⟩ := v.exists_mem_poleSubmodule f
  obtain ⟨c, hc⟩ := exists_K_truncation_of_mem_poleSubmodule v hsurj n hn
  have sum : Good (∑ i ∈ Finset.range n,
      algebraMap K F (c i) * (v.uniformizer ^ (i + 1))⁻¹) :=
    Finset.sum_induction _ Good plus (integral _ (zero_mem _)) (fun i _ => monomial i (c i))
  have combine := plus _ _ (integral _ hc) sum
  rw [sub_add_cancel] at combine
  exact combine

include hp hKp in
theorem residue_power_logDerivative_unit_mul_uniformizer
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (R : v.CanonicalLocalResidueDataK)
    {w : F} (hw0 : w ≠ 0) (hword : v.ord w = 0) :
    ∀ n : ℕ, 1 ≤ n →
      R.res (v.differentialCoeff (KaehlerDifferential.D K F
          (w * v.uniformizer))
        * ((w * v.uniformizer) ^ (n + 1))⁻¹) = 0 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases vanish : (n : K) = 0
    · obtain ⟨m, rfl⟩ := (CharP.cast_eq_zero_iff K p n).mp vanish
      have pos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn; omega
      have smaller : m < p * m := by
        have := Nat.mul_le_mul_right m hp.out.two_le
        omega
      have prev := ih m smaller pos
      rw [differential_integrand_eq_power_mul_logDerivative v hw0] at prev ⊢
      have reduce := res_pow_mul_dlog_unit (p := p) v hint hsurj R hw0 hword
        ((w ^ m * v.uniformizer ^ m)⁻¹)
      rw [prev, zero_pow hp.out.ne_zero, inv_pow, mul_pow, ← pow_mul, ← pow_mul,
        Nat.mul_comm m p] at reduce
      exact reduce
    exact res_differentialCoeff_D_mul_pow_inv_of_surj_of_natCast_ne_zero v hsurj hint R _ hn vanish

include hp hKp in
theorem res_differentialCoeff_D_mul_pow_inv_of_surj
    (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (π' : F) (hπ' : v.ord π' = 1)
    (R : v.CanonicalLocalResidueDataK) {n : ℕ} (hn : 1 ≤ n) :
    R.res (v.differentialCoeff (KaehlerDifferential.D K F π')
      * ((π') ^ (n + 1))⁻¹) = 0 := by
  have nz : π' ≠ 0 := fun h => zero_ne_one (v.ord_zero.symm.trans (h ▸ hπ'))
  obtain ⟨u, eq⟩ := v.exists_unit_mul_zpow nz v.irreducible_uniformizerSubring
  rw [hπ', zpow_one] at eq
  rw [eq]
  exact residue_power_logDerivative_unit_mul_uniformizer (p := p) v hint hsurj R
    (fun h => u.ne_zero (Subtype.ext h)) (v.ord_coe_unit u) n hn

end CharPCartier
end AlgebraicCurve
end
end AlgebraicCurves.Places.Proofs.LocalResidueHigherPole

namespace AlgebraicCurve.Place.CanonicalLocalResidueDataK

open AlgebraicCurves.Places.Proofs.LocalResidueHigherPole.AlgebraicCurve
open AlgebraicCurves.Places.Proofs.LocalResidueHigherPole
open ModularCurve.MilneAvAg9bRd13T2CoordIndepChar3

theorem res_differentialCoeff_D_mul_pow_inv_eq_zero_of_surjective_algebraMap
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : AlgebraicCurve.Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (R : v.CanonicalLocalResidueDataK) {t : F} (ht : v.ord t = 1) {n : ℕ} (hn : 1 ≤ n) :
    R.res (v.differentialCoeff (KaehlerDifferential.D K F t) * (t ^ (n + 1))⁻¹) = 0 := by
  by_cases h : (n : K) = 0
  · have prime : (ringChar K).Prime := by
      apply (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right
      intro zero
      have divides := (CharP.cast_eq_zero_iff K (ringChar K) n).mp h
      rw [zero, zero_dvd_iff] at divides
      omega
    have : Fact (ringChar K).Prime := ⟨prime⟩
    exact res_differentialCoeff_D_mul_pow_inv_of_surj (p := ringChar K) v hint hsurj t ht R hn
  exact res_differentialCoeff_D_mul_pow_inv_of_surj_of_natCast_ne_zero v hsurj hint R t hn h

end AlgebraicCurve.Place.CanonicalLocalResidueDataK
