/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.GenusRiemannIndexCurve
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Constants.MemRangeAlgebraMapIsAlgebraic
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-! # Reduced representatives and places over the generic point -/

@[expose] public section

namespace AlgebraicCurve.ConstantDescent

open Divisor
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs
open IndexOfSpecialty_eq_of_genusReached.AlgebraicCurve
  (lSpaceShiftEquiv gate_riemannInequality_of_genusReached)

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem mem_lSpace_add_divOf_iff [HasPrincipalDivisors K F] {D : Divisor K F} {u : F}
    (hu : u ≠ 0) {y : F} :
    y ∈ LSpace (D + divOf u) ↔ y * u ∈ LSpace D := by
  let e := lSpaceShiftEquiv D hu (divOf_coeff (K := K) u)
  constructor
  · intro h
    exact (e.symm ⟨y, h⟩).property
  · intro h
    let z := e ⟨y * u, h⟩
    have eq : z.val * u = y * u := congrArg Subtype.val (e.symm_apply_apply ⟨y * u, h⟩)
    exact mul_right_cancel₀ hu eq ▸ z.property

theorem divOf_add_mem_lSpace [HasPrincipalDivisors K F] {D : Divisor K F} {f : F} (hf0 : f ≠ 0)
    (hf : f ∈ LSpace D) : 0 ≤ D + divOf f := by
  have sectionOne : (1 : F) ∈ LSpace (D + divOf f) :=
    (mem_lSpace_add_divOf_iff hf0).mpr (by rw [one_mul]; exact hf)
  intro v
  have bound := (mem_lSpace_iff_ord.mp sectionOne).resolve_left one_ne_zero v
  rw [v.ord_one] at bound
  exact neg_nonpos.mp bound

theorem constantsAreBase_of_isAlgClosed [IsAlgClosed K] [IsCurveOver K F]
    (j : F) (hj : Transcendental K j)
    [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F] :
    ConstantsAreBase K F :=
  constantsAreBase_of_isAlgClosed_of_transcendental j hj

theorem exists_riemann_inequality [IsAlgClosed K] [IsCurveOver K F]
    (j : F) (hj : Transcendental K j)
    [hfd : FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F] :
    ∃ γ : ℤ, ∀ D : Divisor K F, Divisor.degree D + 1 - γ ≤ (ell D : ℤ) := by
  have : Algebra.EssFiniteType K F :=
    essFiniteType_of_transcendental_of_finiteDimensional hj hfd
  obtain ⟨-, -, g, _, reached⟩ :=
    stichtenothGenusExists_of_isCurveOver (constantsAreBase_of_isAlgClosed j hj)
  exact ⟨g, gate_riemannInequality_of_genusReached reached⟩

/-- A one-point filtration beginning in degree zero cannot skip rank one. -/
private theorem hit_one [IsCurveOver K F] {D : Divisor K F} (zero : D.degree = 0)
    {P : Place K F} (rat : P.deg = 1) (n : ℕ)
    (pos : 0 < ell (D + (n : ℤ) • Finsupp.single P 1)) :
    ∃ r : ℕ, ell (D + (r : ℤ) • Finsupp.single P 1) = 1 := by
  induction n with
  | zero =>
    have neg : (D - Finsupp.single P 1).degree < 0 := by
      rw [map_sub, zero, degree_single, rat, Nat.cast_one, mul_one]
      decide
    have upper := ell_le_ell_sub_single_add_deg D P
    rw [ell_eq_zero_of_degree_neg neg, rat] at upper
    refine ⟨0, ?_⟩
    rw [Nat.cast_zero, zero_smul, add_zero] at pos ⊢
    omega
  | succ n ih =>
    by_cases prev : 0 < ell (D + (n : ℤ) • Finsupp.single P 1)
    · exact ih prev
    refine ⟨n + 1, ?_⟩
    let B := D + (n : ℤ) • Finsupp.single P 1
    have upper := ell_le_ell_sub_single_add_deg (B + Finsupp.single P 1) P
    rw [add_sub_cancel_right, rat] at upper
    rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc] at pos ⊢
    change ¬0 < ell B at prev
    change 0 < ell (B + Finsupp.single P 1) at pos
    change ell (B + Finsupp.single P 1) = 1
    omega

theorem exists_reduced [IsAlgClosed K] [IsCurveOver K F]
    (j : F) (hj : Transcendental K j)
    [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F]
    (c : Divisor K F) (hc : Divisor.degree c = 0) (P : Place K F) :
    ∃ (r : ℕ) (f : F), f ≠ 0 ∧ f ∈ LSpace (c + (r : ℤ) • Finsupp.single P 1) ∧
      ∀ h ∈ LSpace (c + (r : ℤ) • Finsupp.single P 1), ∃ a : K, a • f = h := by
  obtain ⟨g, lower⟩ := exists_riemann_inequality (K := K) j hj
  have rat := IsCurveOver.deg_eq_one_of_isAlgClosed P
  have start := lower (c + (g.toNat : ℤ) • Finsupp.single P 1)
  rw [map_add, map_zsmul, smul_eq_mul, hc, degree_single, rat, Nat.cast_one, mul_one, mul_one]
    at start
  obtain ⟨r, rank⟩ := hit_one hc rat g.toNat (by omega)
  let B := c + (r : ℤ) • Finsupp.single P 1
  change Module.finrank K (LSpace B) = 1 at rank
  have : Nontrivial (LSpace B) := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank K (LSpace B) by rw [rank]; exact zero_lt_one)
  obtain ⟨f, nz⟩ := exists_ne (0 : LSpace B)
  refine ⟨r, f, fun e => nz (Subtype.ext e), f.property, ?_⟩
  intro h hh
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' f nz).mp rank ⟨h, hh⟩
  exact ⟨a, congrArg Subtype.val ha⟩

end

variable {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F']
  [Algebra K F] [Algebra K' F'] [Algebra F F']

/-- Restriction of the valuation ring gives the specified place. -/
def LiesOver (w' : Place K' F') (v : Place K F) : Prop :=
  w'.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring

/-- The place lies over no place of the original field. -/
def IsGeneric (K F : Type*) [Field K] [Field F] [Algebra K F] [Algebra F F']
    (w' : Place K' F') : Prop := ∀ v : Place K F, ¬ LiesOver w' v

/-- Membership in the maximal ideal of the valuation ring. -/
def InMax (w : Place K' F') (y : F') : Prop := y = 0 ∨ 0 < w.ord y

theorem InMax.sub {w : Place K' F'} {a b : F'} (ha : InMax w a) (hb : InMax w b) :
    InMax w (a - b) :=
  w.vanishesAt_iff.mp ((w.vanishesAt_iff.mpr ha).sub (w.vanishesAt_iff.mpr hb))

theorem InMax.eq_zero_of_algebraMap {w : Place K' F'} {c : K'} (h : InMax w (algebraMap K' F' c)) :
    c = 0 := by
  apply (w.hasValue_algebraMap c).unique
  rw [w.hasValue_iff_vanishesAt_sub, map_zero, sub_zero]
  exact w.vanishesAt_iff.mpr h

theorem InMax.smul_iff (g : SemilinearAut K' F') {w : Place K' F'} {y : F'} :
    InMax (g • w) (g • y) ↔ InMax w y :=
  by rw [InMax, InMax, SemilinearAut.ord_smul, smul_eq_zero_iff_eq]

section

variable [Algebra K K'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']

theorem IsGeneric.full_comap {w : Place K' F'} (hw : IsGeneric K F w) :
    w.toValuationSubring.comap (algebraMap F F') = ⊤ := by
  have constants (a : K) : algebraMap F F' (algebraMap K F a) ∈ w.toValuationSubring := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K K' F']
    exact w.algebraMap_mem' _
  exact Classical.byContradiction fun proper =>
    (Place.exists_toValuationSubring_eq_comap_of_ne_top (algebraMap F F') w constants proper).elim
      fun p eq => hw p eq.symm

theorem IsGeneric.comap_eq_top [CharZero K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {w' : Place K' F'} (hw : IsGeneric K F w') :
    w'.toValuationSubring.comap (algebraMap F F') = ⊤ :=
  hw.full_comap

theorem IsGeneric.algebraMap_mem [CharZero K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {w' : Place K' F'} (hw : IsGeneric K F w') (y : F) :
    algebraMap F F' y ∈ w'.toValuationSubring := by
  change y ∈ w'.toValuationSubring.comap (algebraMap F F')
  rw [hw.full_comap]
  exact ValuationSubring.mem_top y

theorem IsGeneric.ord_algebraMap [CharZero K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {w' : Place K' F'} (hw : IsGeneric K F w') (y : F) :
    w'.ord (algebraMap F F' y) = 0 :=
  w'.ord_eq_zero_of_mem_of_inv_mem (hw.algebraMap_mem x y)
    (by rw [← map_inv₀]; exact hw.algebraMap_mem x _)

theorem IsGeneric.exists_inMax_sub [CharZero K] [IsAlgClosed K'] [IsCurveOver K' F'] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {w' : Place K' F'} (hw : IsGeneric K F w') :
    ∃ t : K', InMax w' (algebraMap F F' x - algebraMap K' F' t) := by
  have rat := w'.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w')
  obtain ⟨t, value, -⟩ := w'.exists_hasValue_of_surjective rat (hw.algebraMap_mem x x)
  exact ⟨t, w'.vanishesAt_iff.mp ((w'.hasValue_iff_vanishesAt_sub _ _).mp value)⟩

theorem IsGeneric.not_mem_range [CharZero K] (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {w' : Place K' F'} (hw : IsGeneric K F w') {t : K'}
    (ht : InMax w' (algebraMap F F' x - algebraMap K' F' t)) :
    t ∉ Set.range (algebraMap K K') := by
  rintro ⟨a, rfl⟩
  have eq : algebraMap K' F' (algebraMap K K' a) = algebraMap F F' (algebraMap K F a) :=
    (IsScalarTower.algebraMap_apply K K' F' a).symm.trans
      (IsScalarTower.algebraMap_apply K F F' a)
  rw [eq, ← map_sub] at ht
  have zero := Or.resolve_right ht (by rw [hw.ord_algebraMap x]; exact lt_irrefl _)
  have old := sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap F F').injective).mp zero)
  exact hx (by rw [old]; exact isAlgebraic_algebraMap a)

end

theorem transcendental_of_not_mem_range [Algebra K K'] [IsAlgClosed K] {t : K'}
    (ht : t ∉ Set.range (algebraMap K K')) : Transcendental K t :=
  fun alg => ht (mem_range_algebraMap_of_isAlgebraic alg)

end AlgebraicCurve.ConstantDescent
