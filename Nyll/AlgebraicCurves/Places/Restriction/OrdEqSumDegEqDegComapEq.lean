/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.DisjointSpanCoefficients
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Restriction.ConstantExtensionValuationRing

import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Algebra.Polynomial.FieldDivision
import Nyll.AlgebraicCurves.Places.ValuationRings.OrdEqNegLogValuationSubringEq

/-!
# Fibres under separable extension of constants

The residue of a primitive element labels each place by an irreducible
factor. A colon ideal for the complementary factor constructs the place.
To recover its local ring, minimize the order of a denominator. This
gives uniqueness, residue generation and preservation of uniformizers.
Normalized valuation comparison then identifies the orders.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_ord_eq_and_sum_deg_eq_deg_of_comap_eq_of_linearDisjoint

noncomputable section

open Polynomial IsLocalRing
open _root_.AlgebraicCurve.Place.ConstantExtensionValuationRing

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace CFEFibreGen

section Residue

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem mem_nonunits_iff_residue_eq_zero (W : Place K F) (g : W.toValuationSubring) :
    (g : F) ∈ W.toValuationSubring.nonunits ↔ IsLocalRing.residue _ g = 0 := by
  exact W.toValuationSubring.coe_mem_nonunits_iff.trans (IsLocalRing.residue_eq_zero_iff g).symm

theorem coe_aeval_mk (W : Place K F) {x : F} (hx : x ∈ W.toValuationSubring) (P : K[X]) :
    ((aeval (⟨x, hx⟩ : W.toValuationSubring) P : W.toValuationSubring) : F) = aeval x P := by
  exact coe_aeval W ⟨x, hx⟩ P

theorem aeval_mem (W : Place K F) {x : F} (hx : x ∈ W.toValuationSubring) (P : K[X]) :
    aeval x P ∈ W.toValuationSubring := by
  exact (coe_aeval_mk W hx P) ▸ (aeval (⟨x, hx⟩ : W.toValuationSubring) P).property

theorem residue_aeval_mk (W : Place K F) {x : F} (hx : x ∈ W.toValuationSubring) (P : K[X]) :
    IsLocalRing.residue _ (⟨aeval x P, aeval_mem W hx P⟩ : W.toValuationSubring)
      = aeval (IsLocalRing.residue _ (⟨x, hx⟩ : W.toValuationSubring)) P := by
  exact (congrArg (IsLocalRing.residue W.toValuationSubring)
    (Subtype.ext (coe_aeval_mk W hx P).symm)).trans (residue_aeval W ⟨x, hx⟩ P)

end Residue

section AlphaW

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

local notation "ι" => algebraMap F₀ F

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem theta_mem {v : Place k F₀} {W : Place K F} (hW : Over v W) (θ : v.toValuationSubring) :
    ι (θ : F₀) ∈ W.toValuationSubring :=
  (mem_iff_of_over hW _).mp θ.property

/-- The residue at the extending place of an element of the original valuation ring. -/
def αW {v : Place k F₀} (W : Place K F) (hW : Over v W) (θ : v.toValuationSubring) :
    W.ResidueField :=
  IsLocalRing.residue _ ⟨ι (θ : F₀), theta_mem hW θ⟩

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem pi_mem_nonunits {v : Place k F₀} {W : Place K F} (hW : Over v W)
    {π : v.toValuationSubring} (hπ : Irreducible π) :
    ι (π : F₀) ∈ W.toValuationSubring.nonunits := by
  exact (nonunits_iff_of_over hW _).mpr
    (v.toValuationSubring.coe_mem_nonunits_iff.mpr
      ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit))

omit [Algebra k F] [IsScalarTower k F₀ F] in
theorem pi_ne_zero {v : Place k F₀} {π : v.toValuationSubring} (hπ : Irreducible π) :
    ι (π : F₀) ≠ 0 := by
  exact (map_ne_zero (algebraMap F₀ F)).mpr fun h => hπ.ne_zero (Subtype.ext h)

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem residue_eq_aeval {v : Place k F₀} {W : Place K F} (hW : Over v W)
    {θ π : v.toValuationSubring} (hπ : Irreducible π) {r r' : F} (hr' : r' ∈ Rv K F v)
    {P : K[X]} (hr : r = aeval (ι (θ : F₀)) P + ι (π : F₀) * r')
    (hrW : r ∈ W.toValuationSubring) :
    IsLocalRing.residue _ (⟨r, hrW⟩ : W.toValuationSubring) = aeval (αW W hW θ) P := by
  let y : W.toValuationSubring := ⟨ι (θ : F₀), theta_mem hW θ⟩
  let z : W.toValuationSubring := ⟨ι (π : F₀), theta_mem hW π⟩
  let a : W.toValuationSubring := ⟨r', Rv_le_of_over hW hr'⟩
  have decomposition : (⟨r, hrW⟩ : W.toValuationSubring) = aeval y P + z * a := by
    apply Subtype.ext
    change r = ((aeval y P : W.toValuationSubring) : F) + ι (π : F₀) * r'
    rw [coe_aeval]
    exact hr
  have vanish := (mem_nonunits_iff_residue_eq_zero W z).mp (pi_mem_nonunits hW hπ)
  rw [decomposition, map_add, map_mul, vanish, zero_mul, add_zero]
  exact residue_aeval W y P

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem mem_of_decomp {v : Place k F₀} {W : Place K F} (hW : Over v W)
    {θ π : v.toValuationSubring} (_hπ : Irreducible π) {r r' : F} (hr' : r' ∈ Rv K F v)
    {P : K[X]} (hr : r = aeval (ι (θ : F₀)) P + ι (π : F₀) * r') :
    r ∈ W.toValuationSubring := by
  exact hr.symm ▸ add_mem (aeval_mem W (theta_mem hW θ) P)
    (mul_mem (theta_mem hW π) (Rv_le_of_over hW hr'))

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem mem_nonunits_iff_aeval_eq_zero {v : Place k F₀} {W : Place K F} (hW : Over v W)
    {θ π : v.toValuationSubring} (hπ : Irreducible π) {r r' : F} (hr' : r' ∈ Rv K F v)
    {P : K[X]} (hr : r = aeval (ι (θ : F₀)) P + ι (π : F₀) * r') :
    r ∈ W.toValuationSubring.nonunits ↔ aeval (αW W hW θ) P = 0 := by
  have regular := mem_of_decomp hW hπ hr' hr
  exact (mem_nonunits_iff_residue_eq_zero W ⟨r, regular⟩).trans
    (iff_of_eq (congrArg (· = 0) (residue_eq_aeval hW hπ hr' hr regular)))

private theorem evaluationProduct {v : Place k F₀} {θ π : v.toValuationSubring}
    (hπ : Irreducible π) {p q : K[X]}
    (eq : p * q = (minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)) :
    ∃ c ∈ Rv K F v, aeval (ι (θ : F₀)) p * aeval (ι (θ : F₀)) q = ι (π : F₀) * c := by
  obtain ⟨g, factor⟩ := exists_aeval_minpoly_eq v hπ (θ := θ)
  refine ⟨_, coe_mem_Rv v g, ?_⟩
  rw [← map_mul, eq, ← algebraMap_coe_aeval, factor]
  exact map_mul ι (π : F₀) (g : F₀)

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
private theorem vanishing {v : Place k F₀} {W : Place K F} (hW : Over v W)
    (θ : v.toValuationSubring) (p : K[X]) :
    aeval (ι (θ : F₀)) p ∈ W.toValuationSubring.nonunits ↔ aeval (αW W hW θ) p = 0 := by
  rw [← coe_aeval_mk W (theta_mem hW θ) p, mem_nonunits_iff_residue_eq_zero, residue_aeval]
  rfl

theorem aeval_alpha_minpoly_map {v : Place k F₀} {W : Place K F} (hW : Over v W)
    {θ π : v.toValuationSubring} (hπ : Irreducible π) :
    aeval (αW W hW θ) ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)) = 0 := by
  apply (vanishing hW θ _).mp
  obtain ⟨g, factor⟩ := exists_aeval_minpoly_eq v hπ (θ := θ)
  rw [← algebraMap_coe_aeval, factor]
  change ι ((π : F₀) * (g : F₀)) ∈ _
  rw [map_mul]
  exact W.toValuationSubring.mul_mem_nonunits (pi_mem_nonunits hW hπ) (theta_mem hW g)

theorem isIntegral_alpha {v : Place k F₀} [Module.Finite k v.ResidueField] {W : Place K F}
    (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π) :
    IsIntegral K (αW W hW θ) := by
  have hint : IsIntegral k (IsLocalRing.residue _ θ) := IsIntegral.of_finite k _
  refine ⟨(minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K),
    (minpoly.monic hint).map _, ?_⟩
  rw [← aeval_def]
  exact aeval_alpha_minpoly_map hW hπ

/-- The minimal polynomial over the extended constants of the selected residue element. -/
def pW {v : Place k F₀} (W : Place K F) (hW : Over v W) (θ : v.toValuationSubring) : K[X] :=
  minpoly K (αW W hW θ)

theorem pW_monic {v : Place k F₀} [Module.Finite k v.ResidueField] {W : Place K F}
    (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π) : (pW W hW θ).Monic :=
  minpoly.monic (isIntegral_alpha hW hπ)

theorem pW_irreducible {v : Place k F₀} [Module.Finite k v.ResidueField] {W : Place K F}
    (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π) :
    Irreducible (pW W hW θ) :=
  minpoly.irreducible (isIntegral_alpha hW hπ)
omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem pW_dvd_iff {v : Place k F₀} {W : Place K F} (hW : Over v W)
    (θ : v.toValuationSubring) (P : K[X]) :
    pW W hW θ ∣ P ↔ aeval (αW W hW θ) P = 0 := by
  exact ⟨fun d => Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero d (minpoly.aeval K _),
    minpoly.dvd K _⟩

theorem pW_dvd_minpoly_map {v : Place k F₀} {W : Place K F} (hW : Over v W)
    {θ π : v.toValuationSubring} (hπ : Irreducible π) :
    pW W hW θ ∣ (minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K) :=
  (pW_dvd_iff hW θ _).mpr (aeval_alpha_minpoly_map hW hπ)
omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem mem_nonunits_iff_pW_dvd {v : Place k F₀} {W : Place K F} (hW : Over v W)
    {θ π : v.toValuationSubring} (hπ : Irreducible π) {r r' : F} (hr' : r' ∈ Rv K F v)
    {P : K[X]} (hr : r = aeval (ι (θ : F₀)) P + ι (π : F₀) * r') :
    r ∈ W.toValuationSubring.nonunits ↔ pW W hW θ ∣ P := by
  rw [mem_nonunits_iff_aeval_eq_zero hW hπ hr' hr, pW_dvd_iff]

/-- The quotient of the original residue polynomial by its minimal polynomial over extended
constants. -/
def qW {v : Place k F₀} (W : Place K F) (hW : Over v W) (θ : v.toValuationSubring) : K[X] :=
  ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)) /ₘ pW W hW θ

theorem pW_mul_qW {v : Place k F₀} [Module.Finite k v.ResidueField] {W : Place K F}
    (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π) :
    pW W hW θ * qW W hW θ = (minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K) := by
  obtain ⟨q, e⟩ := pW_dvd_minpoly_map (θ := θ) hW hπ
  rw [qW, e, mul_divByMonic_cancel_left q (pW_monic hW hπ)]

theorem e_notMem_nonunits {v : Place k F₀} [Module.Finite k v.ResidueField] {W : Place K F}
    (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable) :
    aeval (ι (θ : F₀)) (qW W hW θ) ∉ W.toValuationSubring.nonunits := by
  intro bad
  have d := (pW_dvd_iff hW θ _).mpr ((vanishing hW θ _).mp bad)
  exact (pW_irreducible hW hπ (θ := θ)).not_isUnit
    (hsep.squarefree _ ((mul_dvd_mul_left _ d).trans (dvd_of_eq (pW_mul_qW hW hπ))))

theorem e_mul_eq {v : Place k F₀} [Module.Finite k v.ResidueField] {W : Place K F}
    (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    {r : F} (hr : r ∈ Rv K F v) (hru : r ∈ W.toValuationSubring.nonunits) :
    ∃ r₂ ∈ Rv K F v, aeval (ι (θ : F₀)) (qW W hW θ) * r = ι (π : F₀) * r₂ := by
  obtain ⟨p, z, hz, expansion⟩ := exists_decomp v hπ hθ hr
  obtain ⟨g, eq⟩ := (mem_nonunits_iff_pW_dvd hW hπ hz expansion).mp hru
  obtain ⟨c, hc, prod⟩ := evaluationProduct (F := F) hπ (pW_mul_qW (θ := θ) hW hπ)
  have eval (g : K[X]) := aeval_mem_Rv (K := K) (F := F) v (coe_mem_Rv v θ) g
  refine ⟨_, add_mem (mul_mem hc (eval g)) (mul_mem hz (eval (qW W hW θ))), ?_⟩
  rw [expansion, eq, map_mul, mul_add, mul_add, ← mul_assoc,
    mul_comm _ (aeval (ι (θ : F₀)) (pW W hW θ)),
    prod, mul_assoc]
  ring

end AlphaW

section Uniqueness

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

local notation "ι" => algebraMap F₀ F

theorem exists_factor {v : Place k F₀} [Module.Finite k v.ResidueField] {W : Place K F}
    (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable)
    {r : F} (hr : r ∈ Rv K F v) (hr0 : r ≠ 0) :
    ∃ n : ℕ, ∃ s ∈ Rv K F v, ∃ u ∈ Rv K F v, s ∉ W.toValuationSubring.nonunits ∧
      u ∉ W.toValuationSubring.nonunits ∧ s * r = ι (π : F₀) ^ n * u := by
  set e := aeval (ι (θ : F₀)) (qW W hW θ) with he
  have heR : e ∈ Rv K F v := aeval_mem_Rv v (coe_mem_Rv v θ) _
  have heu : e ∉ W.toValuationSubring.nonunits := e_notMem_nonunits hW hπ hsep
  exact exists_factor_of_nonunits_mul_eq hW (pi_mem_nonunits hW hπ) (pi_ne_zero hπ)
    heR heu (fun hr' hru' => e_mul_eq hW hπ hθ hr' hru') hr hr0

/-- Every local element is a fraction with a denominator avoiding the chosen centre. -/
private theorem clearDenominator {v : Place k F₀} [Module.Finite k v.ResidueField]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    {W : Place K F} (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable)
    {x : F} (hx : x ∈ W.toValuationSubring) :
    ∃ d ∈ Rv K F v, d ∉ W.toValuationSubring.nonunits ∧ x * d ∈ Rv K F v := by
  classical
  let D (n : ℕ) := ∃ d ∈ Rv K F v, d ≠ 0 ∧ x * d ∈ Rv K F v ∧ (W.ord d).toNat = n
  have start : ∃ n, D n := by
    obtain ⟨a, ha, d, hd, nz, eq⟩ := exists_div v hgen x
    exact ⟨_, d, hd, nz, ((eq_div_iff nz).mp eq).symm ▸ ha, rfl⟩
  obtain ⟨d, hd, nz, num, order⟩ := Nat.find_spec start
  refine ⟨d, hd, ?_, num⟩
  intro bad
  let e := aeval (ι (θ : F₀)) (qW W hW θ)
  have unit : e ∉ W.toValuationSubring.nonunits := e_notMem_nonunits hW hπ hsep
  have regular : e ∈ W.toValuationSubring := aeval_mem W (theta_mem hW θ) _
  obtain ⟨b, hb, den⟩ := e_mul_eq hW hπ hθ hd bad
  obtain ⟨a, ha, top⟩ := e_mul_eq hW hπ hθ num (mul_mem_nonunits _ hx bad)
  have nonzero : b ≠ 0 := right_ne_zero_of_mul
    (show ι (π : F₀) *
      b ≠ 0 by rw [← den]; exact mul_ne_zero (ne_zero_of_notMem_nonunits _ unit) nz)
  have cancel : x * b = a := by
    apply mul_left_cancel₀ (pi_ne_zero (F := F) hπ)
    rw [mul_left_comm, ← den, ← top, mul_left_comm x]
  have lower := Nat.find_min' start (show D (W.ord b).toNat from
    ⟨b, hb, nonzero, cancel.symm ▸ ha, rfl⟩)
  have pos := ord_pos_of_mem_nonunits W (pi_mem_nonunits hW hπ) (pi_ne_zero hπ)
  have nonneg := W.ord_nonneg_of_mem (Rv_le_of_over hW hb)
  have compare := congrArg W.ord den
  rw [W.ord_mul (ne_zero_of_notMem_nonunits _ unit) nz,
    W.ord_mul (pi_ne_zero hπ) nonzero, ord_eq_zero_of_notMem_nonunits W regular unit] at compare
  omega

theorem ord_pi_eq_one {v : Place k F₀} [Module.Finite k v.ResidueField]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    {W : Place K F} (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable) :
    W.ord (ι (π : F₀)) = 1 := by
  obtain ⟨x, order⟩ := W.exists_ord_eq_one
  have nz : x ≠ 0 := fun h => zero_ne_one ((h.symm ▸ W.ord_zero : W.ord x = 0).symm.trans order)
  have reg := W.integral_iff_order.mpr (show 0 ≤ W.ord x by omega)
  obtain ⟨d, hd, unit, num⟩ := clearDenominator hgen hW hπ hθ hsep reg
  have nd := ne_zero_of_notMem_nonunits _ unit
  have od := ord_eq_zero_of_notMem_nonunits W (Rv_le_of_over hW hd) unit
  obtain ⟨n, s, hs, u, hu, us, uu, eq⟩ := exists_factor hW hπ hθ hsep num (mul_ne_zero nz nd)
  have pos := ord_pos_of_mem_nonunits W (pi_mem_nonunits hW hπ) (pi_ne_zero hπ)
  have cmp := congrArg W.ord eq
  rw [W.ord_mul (ne_zero_of_notMem_nonunits _ us) (mul_ne_zero nz nd), W.ord_mul nz nd,
    W.ord_mul (pow_ne_zero n (pi_ne_zero hπ)) (ne_zero_of_notMem_nonunits _ uu),
    ord_eq_zero_of_notMem_nonunits W (Rv_le_of_over hW hs) us,
    ord_eq_zero_of_notMem_nonunits W (Rv_le_of_over hW hu) uu, order, od,
    zero_add, add_zero, add_zero, ← zpow_natCast, W.ord_zpow] at cmp
  exact Int.eq_one_of_dvd_one pos.le ⟨n, cmp.trans (mul_comm _ _)⟩

theorem ord_algebraMap_eq {v : Place k F₀} [Module.Finite k v.ResidueField]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    {W : Place K F} (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable) (f : F₀) :
    W.ord (ι f) = v.ord f := by
  rcases eq_or_ne f 0 with rfl | ne
  · rw [map_zero, W.ord_zero, v.ord_zero]
  let w := W.adicValuation.comap ι
  have ring : w.valuationSubring = v.toValuationSubring := by
    apply SetLike.ext
    intro x
    exact (W.mem_iff_adicValuation_le_one (f := ι x)).symm.trans (mem_iff_of_over hW x).symm
  have uniformizer : w (π : F₀) = WithZero.exp (-1 : ℤ) := by
    change W.adicValuation (ι (π : F₀)) = _
    rw [W.adicValuation_eq_exp_neg_ord (pi_ne_zero hπ), ord_pi_eq_one hgen hW hπ hθ hsep]
  exact (v.ord_eq_neg_log_of_valuationSubring_eq w ring uniformizer ne).symm

theorem residue_mem_adjoin_of_mem_Rv {v : Place k F₀} [Module.Finite k v.ResidueField]
    {W : Place K F} (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    {n : F} (hn : n ∈ Rv K F v) (hnW : n ∈ W.toValuationSubring) :
    IsLocalRing.residue _ (⟨n, hnW⟩ : W.toValuationSubring)
      ∈ IntermediateField.adjoin K {αW W hW θ} := by
  obtain ⟨P, n', hn', hnP⟩ := exists_decomp v hπ hθ hn
  rw [residue_eq_aeval hW hπ hn' hnP hnW]
  exact IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K _)

theorem adjoin_alpha_eq_top {v : Place k F₀} [Module.Finite k v.ResidueField]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    {W : Place K F} (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable) :
    IntermediateField.adjoin K {αW W hW θ} = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨d, hd, unit, num⟩ := clearDenominator hgen hW hπ hθ hsep x.property
  let b : W.toValuationSubring := ⟨d, Rv_le_of_over hW hd⟩
  have nz : IsLocalRing.residue _ b ≠ 0 := mt (mem_nonunits_iff_residue_eq_zero W b).mpr unit
  have eq : IsLocalRing.residue _ x =
      IsLocalRing.residue _ (x * b) / IsLocalRing.residue _ b := by
    rw [map_mul, mul_div_cancel_right₀ _ nz]
  rw [eq]
  exact div_mem (residue_mem_adjoin_of_mem_Rv hW hπ hθ num (x * b).property)
    (residue_mem_adjoin_of_mem_Rv hW hπ hθ hd b.property)

theorem finrank_residueField_eq {v : Place k F₀} [Module.Finite k v.ResidueField]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    {W : Place K F} (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable) :
    Module.finrank K W.ResidueField = (pW W hW θ).natDegree := by
  have rank := IntermediateField.adjoin.finrank (isIntegral_alpha hW hπ (θ := θ))
  rw [adjoin_alpha_eq_top hgen hW hπ hθ hsep, IntermediateField.finrank_top'] at rank
  exact rank

theorem deg_eq_natDegree_pW {v : Place k F₀} [Module.Finite k v.ResidueField]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    {W : Place K F} (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable) :
    W.deg = (pW W hW θ).natDegree :=
  finrank_residueField_eq hgen hW hπ hθ hsep

theorem finite_residueField {v : Place k F₀} [Module.Finite k v.ResidueField]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    {W : Place K F} (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable) :
    Module.Finite K W.ResidueField := by
  apply Module.finite_of_finrank_pos
  rw [finrank_residueField_eq hgen hW hπ hθ hsep]
  exact (pW_irreducible hW hπ).natDegree_pos

theorem nonunits_iff_of_pW_eq {v : Place k F₀} [Module.Finite k v.ResidueField]
    {W₁ W₂ : Place K F} (hW₁ : Over v W₁) (hW₂ : Over v W₂)
    {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hp : pW W₁ hW₁ θ = pW W₂ hW₂ θ) {r : F} (hr : r ∈ Rv K F v) :
    r ∈ W₁.toValuationSubring.nonunits ↔ r ∈ W₂.toValuationSubring.nonunits := by
  obtain ⟨P, r', hr', hrP⟩ := exists_decomp v hπ hθ hr
  rw [mem_nonunits_iff_pW_dvd hW₁ hπ hr' hrP, mem_nonunits_iff_pW_dvd hW₂ hπ hr' hrP, hp]

theorem eq_of_pW_eq {v : Place k F₀} [Module.Finite k v.ResidueField]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    {W₁ W₂ : Place K F} (hW₁ : Over v W₁) (hW₂ : Over v W₂)
    {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable)
    (hp : pW W₁ hW₁ θ = pW W₂ hW₂ θ) : W₁ = W₂ := by
  apply Place.eq_of_toValuationSubring_le
  intro x hx
  obtain ⟨d, hd, unit, num⟩ := clearDenominator hgen hW₁ hπ hθ hsep hx
  have unit' := mt (nonunits_iff_of_pW_eq hW₁ hW₂ hπ hθ hp hd).mpr unit
  have mem := mul_mem (Rv_le_of_over hW₂ num)
    (W₂.toValuationSubring.inv_mem_of_not_mem_nonunits unit')
  rwa [mul_assoc, mul_inv_cancel₀ (ne_zero_of_notMem_nonunits _ unit), mul_one] at mem

end Uniqueness

section Existence

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

local notation "ι" => algebraMap F₀ F

theorem exists_place_of_factor
    (hLD : ∀ (n : ℕ) (f : Fin n → F₀) (c : Fin n → K), LinearIndependent k f →
      ∑ i, algebraMap K F (c i) * algebraMap F₀ F (f i) = 0 → ∀ i, c i = 0)
    (hsepx : ∃ x : F, FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F ∧
      Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F)
    (v : Place k F₀) [Module.Finite k v.ResidueField] {θ π : v.toValuationSubring}
    (hπ : Irreducible π) {p : K[X]} (hpm : p.Monic) (hpi : Irreducible p)
    (hpd : p ∣ (minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)) :
    ∃ W : Place K F, ∃ hW : Over v W, pW W hW θ = p := by
  obtain ⟨q, factor⟩ := hpd
  have monic := (minpoly.monic (IsIntegral.of_finite k (IsLocalRing.residue _ θ))).map
    (algebraMap k K)
  have nq : q ≠ 0 := right_ne_zero_of_mul (show p * q ≠ 0 by rw [← factor]; exact monic.ne_zero)
  have small : q.natDegree < (minpoly k (IsLocalRing.residue _ θ)).natDegree := by
    have eq := congrArg natDegree factor
    rw [natDegree_map, natDegree_mul hpi.ne_zero nq] at eq
    have pos := hpi.natDegree_pos
    omega
  let A := (Rv K F v).toSubring
  let parameter : A := ⟨ι (π : F₀), coe_mem_Rv v π⟩
  let value (g : K[X]) : A := ⟨aeval (ι (θ : F₀)) g, aeval_mem_Rv v (coe_mem_Rv v θ) g⟩
  -- The annihilator of q modulo the old uniformizer contains both required equations.
  let I : Ideal A := (Ideal.span {parameter}).colon (Ideal.span {value q})
  have proper : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one]
    intro one
    rw [Ideal.mem_colon_span_singleton, one_mul, Ideal.mem_span_singleton] at one
    obtain ⟨c, eq⟩ := one
    exact aeval_ne_pi_mul hLD v hπ nq small c.property (congrArg Subtype.val eq)
  have param : parameter ∈ I := by
    rw [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have killed : value p ∈ I := by
    obtain ⟨c, hc, prod⟩ := evaluationProduct (F := F) hπ factor.symm
    rw [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton]
    exact ⟨⟨c, hc⟩, Subtype.ext prod⟩
  obtain ⟨V, incl, centered⟩ := Ideal.image_subset_nonunits_valuationSubring I proper
  have van : ι (π : F₀) ∈ V.nonunits := centered ⟨parameter, param, rfl⟩
  have pole : (ι (π : F₀))⁻¹ ∉ V :=
    (V.mem_nonunits_iff_or.mp van).resolve_left (pi_ne_zero hπ)
  obtain ⟨t, fin, _⟩ := hsepx
  obtain ⟨W, eq⟩ := Place.exists_of_valuationSubring_of_finiteDimensional (K := K) t V
    (fun c => incl ((Rv K F v).algebraMap_mem c))
    (fun top => pole (top.symm ▸ ValuationSubring.mem_top _))
  have over : Over v W := by
    unfold Over
    rw [eq]
    symm
    apply ValuationSubring.eq_of_le_of_ne_top v.toValuationSubring
    · exact fun x hx => incl (algebraMap_mem_Rv v hx)
    · intro top
      have mem : (π : F₀)⁻¹ ∈ V.comap ι := top.symm ▸ ValuationSubring.mem_top _
      exact pole (by rw [← map_inv₀]; exact mem)
  have root : aeval (αW W over θ) p = 0 := by
    apply (vanishing over θ p).mp
    rw [eq]
    exact centered ⟨value p, killed, rfl⟩
  have div := (pW_dvd_iff over θ p).mpr root
  refine ⟨W, over, eq_of_monic_of_associated (pW_monic over hπ) hpm ?_⟩
  exact (pW_irreducible over hπ).associated_of_dvd hpi div

end Existence

section Counting

variable {K : Type*} [Field K]

open Classical in
/-- The finite set of normalized irreducible factors of the polynomial. -/
def monicFactors (μ : K[X]) : Finset K[X] :=
  (UniqueFactorizationMonoid.normalizedFactors μ).toFinset

theorem mem_monicFactors_iff {μ : K[X]} (hμ : μ ≠ 0) (p : K[X]) :
    p ∈ monicFactors μ ↔ p.Monic ∧ Irreducible p ∧ p ∣ μ := by
  classical
  rw [monicFactors, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hμ]
  exact and_left_comm

theorem sum_natDegree_monicFactors {μ : K[X]} (hm : μ.Monic) (hsq : Squarefree μ) :
    ∑ p ∈ monicFactors μ, p.natDegree = μ.natDegree := by
  classical
  have distinct := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
    hm.ne_zero).mp hsq
  have product : ∏ p ∈ monicFactors μ, p = μ := by
    rw [monicFactors, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, distinct.dedup,
      Multiset.map_id',  UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero,
      hm.normalize_eq_self]
  have monic (p : K[X]) (hp : p ∈ monicFactors μ) :=
    ((mem_monicFactors_iff hm.ne_zero p).mp hp).1
  exact (natDegree_prod_of_monic _ _ monic).symm.trans (congrArg natDegree product)

end Counting

end CFEFibreGen
end AlgebraicCurve

open _root_.AlgebraicCurve AlgebraicCurve AlgebraicCurve.CFEFibreGen Polynomial in
theorem _root_.AlgebraicCurve.Place.ord_eq_and_sum_deg_eq_deg_of_comap_eq_of_linearDisjoint
    {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
    [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
    [IsScalarTower k K F] [IsScalarTower k F₀ F]
    (hsepx : ∃ x : F, FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F ∧
      Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (hLD : ∀ (n : ℕ) (f : Fin n → F₀) (c : Fin n → K), LinearIndependent k f →
      ∑ i, algebraMap K F (c i) * algebraMap F₀ F (f i) = 0 → ∀ i, c i = 0)
    (v : AlgebraicCurve.Place k F₀) [Module.Finite k v.ResidueField]
    [Algebra.IsSeparable k v.ResidueField] :
    {W : AlgebraicCurve.Place K F |
        W.toValuationSubring.comap (algebraMap F₀ F) = v.toValuationSubring}.Finite ∧
    (∀ W : AlgebraicCurve.Place K F,
        W.toValuationSubring.comap (algebraMap F₀ F) = v.toValuationSubring →
      (∀ f : F₀, W.ord (algebraMap F₀ F f) = v.ord f) ∧ Module.Finite K W.ResidueField) ∧
    ∀ T : Finset (AlgebraicCurve.Place K F),
      (∀ W, W ∈ T ↔ W.toValuationSubring.comap (algebraMap F₀ F) = v.toValuationSubring) →
      ∑ W ∈ T, W.deg = v.deg := by
  classical
  obtain ⟨z, gen⟩ := Field.exists_primitive_element k v.ResidueField
  obtain ⟨θ, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨π, irr⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  let μ := (minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)
  have monic : μ.Monic := (minpoly.monic (IsIntegral.of_finite k _)).map _
  have sep : μ.Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable k (IsLocalRing.residue _ θ))
  have factor (W : Place K F) (hw : Over v W) : pW W hw θ ∈ monicFactors μ :=
    (mem_monicFactors_iff monic.ne_zero _).mpr
      ⟨pW_monic hw irr, pW_irreducible hw irr, pW_dvd_minpoly_map hw irr⟩
  let fibre := {W : Place K F | Over v W}
  let label (W : fibre) : monicFactors μ := ⟨pW W.val W.property θ, factor W.val W.property⟩
  have bij : Function.Bijective label := by
    constructor
    · intro W U e
      exact Subtype.ext (eq_of_pW_eq hgen W.property U.property irr gen sep
        (congrArg Subtype.val e))
    · rintro ⟨p, hp⟩
      obtain ⟨m, i, d⟩ := (mem_monicFactors_iff monic.ne_zero p).mp hp
      obtain ⟨W, hw, eq⟩ := exists_place_of_factor hLD hsepx v irr m i d
      exact ⟨⟨W, hw⟩, Subtype.ext eq⟩
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective label bij.1), fun W hw =>
    ⟨ord_algebraMap_eq hgen hw irr gen sep, finite_residueField hgen hw irr gen sep⟩, ?_⟩
  intro T enum
  let toFibre : T ≃ fibre :=
    { toFun := fun W => ⟨W, (enum W).mp W.property⟩
      invFun := fun W => ⟨W, (enum W).mpr W.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := toFibre.trans (Equiv.ofBijective label bij)
  calc
    ∑ W ∈ T, W.deg = ∑ p ∈ monicFactors μ, p.natDegree := by
      rw [← Finset.sum_attach T (fun W => W.deg),
        ← Finset.sum_attach (monicFactors μ) (fun p => p.natDegree)]
      exact Fintype.sum_equiv e (fun W => W.val.deg) (fun p => p.val.natDegree)
        (fun W => deg_eq_natDegree_pW hgen ((enum W).mp W.property) irr gen sep)
    _ = μ.natDegree := sum_natDegree_monicFactors monic sep.squarefree
    _ = v.deg := by rw [natDegree_map, natDegree_minpoly_eq_deg v gen]

end
end AlgebraicCurves.Places.Proofs.Place_ord_eq_and_sum_deg_eq_deg_of_comap_eq_of_linearDisjoint
end ProofImplementation
