/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

public import Mathlib.Algebra.Group.Units.Hom

/-! # Residue evaluation on regular functions and divisor supports -/

@[expose] public section

noncomputable section

open IsLocalRing

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

/-- All residue classes are represented by constants. -/
def IsRational : Prop := Function.Surjective (algebraMap K v.ResidueField)

theorem algebraMap_residueField_injective :
    Function.Injective (algebraMap K v.ResidueField) :=
  (algebraMap K v.ResidueField).injective

/-- A retraction on constants, defined even at a nonrational place. -/
def residueInv : v.ResidueField → K := Function.invFun (algebraMap K v.ResidueField)

theorem residueInv_algebraMap (a : K) : v.residueInv (algebraMap K v.ResidueField a) = a :=
  Function.leftInverse_invFun v.algebraMap_residueField_injective a

theorem algebraMap_residueInv (hv : v.IsRational) (x : v.ResidueField) :
    algebraMap K v.ResidueField (v.residueInv x) = x := by
  obtain ⟨a, rfl⟩ := hv x
  exact congrArg (algebraMap K v.ResidueField) (v.residueInv_algebraMap a)

open Classical in
/-- Extend the residue retraction to the function field by zero at poles. -/
def evalAt (f : F) : K :=
  if hf : f ∈ v.toValuationSubring then
    v.residueInv (residue v.toValuationSubring ⟨f, hf⟩)
  else 0

theorem evalAt_of_mem {f : F} (hf : f ∈ v.toValuationSubring) :
    v.evalAt f = v.residueInv (residue v.toValuationSubring ⟨f, hf⟩) :=
  dite_eq_left hf

/-- Equality of residues suffices even if the residue retraction is not a ring map. -/
theorem evalAt_congr {f g : F} (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring)
    (h : f - g = 0 ∨ 0 < v.ord (f - g)) : v.evalAt f = v.evalAt g := by
  rw [v.evalAt_of_mem hf, v.evalAt_of_mem hg]
  apply congrArg v.residueInv
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos (sub_mem hf hg)).mpr h

theorem algebraMap_evalAt (hv : v.IsRational) {f : F} (hf : f ∈ v.toValuationSubring) :
    algebraMap K v.ResidueField (v.evalAt f)
      = residue v.toValuationSubring (⟨f, hf⟩ : v.toValuationSubring) :=
  (congrArg (algebraMap K v.ResidueField) (v.evalAt_of_mem hf)).trans
    (v.algebraMap_residueInv hv _)

theorem residue_eq_algebraMap_evalAt (hv : v.IsRational) (a : v.toValuationSubring) :
    residue v.toValuationSubring a = algebraMap K v.ResidueField (v.evalAt (a : F)) :=
  (v.algebraMap_evalAt hv a.property).symm

theorem evalAt_algebraMap {K F : Type*} [Field K] [Field F]
  [Algebra K F] (v : Place K F) (a : K) : v.evalAt (algebraMap K F a) = a := by
  have constant : residue v.toValuationSubring (algebraMap K v.toValuationSubring a) =
      algebraMap K v.ResidueField a := by
    rw [← ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K v.toValuationSubring v.ResidueField]
  exact (v.evalAt_of_mem (v.algebraMap_mem' a)).trans
    ((congrArg v.residueInv constant).trans (v.residueInv_algebraMap a))

@[simp]
theorem evalAt_one : v.evalAt (1 : F) = 1 := by
  simpa only [map_one] using v.evalAt_algebraMap 1

/-- At a rational place, evaluation restricted to the local ring is a ring homomorphism. -/
def regularEvaluation (hv : v.IsRational) : v.toValuationSubring →+* K where
  toFun a := v.evalAt a.val
  map_zero' := by simpa only [map_zero] using! v.evalAt_algebraMap 0
  map_one' := v.evalAt_one
  map_add' a b := by
    apply v.algebraMap_residueField_injective
    rw [map_add, ← v.residue_eq_algebraMap_evalAt hv (a + b),
      ← v.residue_eq_algebraMap_evalAt hv a, ← v.residue_eq_algebraMap_evalAt hv b, map_add]
  map_mul' a b := by
    apply v.algebraMap_residueField_injective
    rw [map_mul, ← v.residue_eq_algebraMap_evalAt hv (a * b),
      ← v.residue_eq_algebraMap_evalAt hv a, ← v.residue_eq_algebraMap_evalAt hv b, map_mul]

/-- The kernel of regular evaluation is the maximal ideal. -/
theorem regularEvaluation_eq_zero (hv : v.IsRational) (a : v.toValuationSubring) :
    v.regularEvaluation hv a = 0 ↔ a ∈ maximalIdeal v.toValuationSubring := by
  change v.evalAt (a : F) = 0 ↔ _
  rw [← residue_eq_zero_iff, v.residue_eq_algebraMap_evalAt hv a,
    map_eq_zero_iff _ v.algebraMap_residueField_injective]

theorem sub_evalAt_mem_maximalIdeal (hv : v.IsRational) {f : F} (hf : f ∈ v.toValuationSubring) :
    (⟨f, hf⟩ - algebraMap K v.toValuationSubring (v.evalAt f) : v.toValuationSubring) ∈
      maximalIdeal v.toValuationSubring := by
  apply (v.regularEvaluation_eq_zero hv _).mp
  rw [map_sub]
  exact sub_eq_zero.mpr (v.evalAt_algebraMap (v.evalAt f)).symm

theorem evalAt_add_of_mem (hv : v.IsRational) {f g : F}
    (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) :
    v.evalAt (f + g) = v.evalAt f + v.evalAt g :=
  map_add (v.regularEvaluation hv) ⟨f, hf⟩ ⟨g, hg⟩

theorem evalAt_sub_of_mem (hv : v.IsRational) {f g : F}
    (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) :
    v.evalAt (f - g) = v.evalAt f - v.evalAt g :=
  map_sub (v.regularEvaluation hv) ⟨f, hf⟩ ⟨g, hg⟩

theorem evalAt_mul {K F : Type*} [Field K] [Field F] [Algebra K F]
  (v : Place K F) (hv : v.IsRational) {f g : F} (hf : f ∈ v.toValuationSubring) (hg :
  g ∈ v.toValuationSubring) : v.evalAt (f * g) = v.evalAt f * v.evalAt g :=
  map_mul (v.regularEvaluation hv) ⟨f, hf⟩ ⟨g, hg⟩

theorem evalAt_smul_of_mem (hv : v.IsRational) (c : K) {f : F}
    (hf : f ∈ v.toValuationSubring) : v.evalAt (c • f) = c * v.evalAt f := by
  rw [Algebra.smul_def]
  exact (v.evalAt_mul hv (v.algebraMap_mem' c) hf).trans
    (congrArg (fun x => x * v.evalAt f) (v.evalAt_algebraMap c))

theorem evalAt_eq_zero_of_ord_pos {g : F} (hg0 : g ≠ 0) (hpos : 0 < v.ord g) :
    v.evalAt g = 0 := by
  have vanishes := v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos (v.mem_of_ord_nonneg hg0 hpos.le)
  have zero := (residue_eq_zero_iff _).mpr (vanishes.mpr (.inr hpos))
  rw [v.evalAt_of_mem (v.mem_of_ord_nonneg hg0 hpos.le), zero]
  simpa only [map_zero] using v.residueInv_algebraMap 0

theorem isUnit_mk_of_ord_eq_zero {f : F} (hf : f ≠ 0) (h : v.ord f = 0) :
    IsUnit (⟨f, v.mem_of_ord_nonneg hf h.ge⟩ : v.toValuationSubring) := by
  by_contra bad
  have member : (⟨f, v.mem_of_ord_nonneg hf h.ge⟩ : v.toValuationSubring) ∈
      maximalIdeal v.toValuationSubring := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact bad
  rcases (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos
    (v.mem_of_ord_nonneg hf h.ge)).mp member with zero | pos
  · exact hf zero
  · exact pos.ne' h

theorem residue_ne_zero_of_ord_eq_zero {f : F} (hf : f ≠ 0) (h : v.ord f = 0) :
    residue v.toValuationSubring (⟨f, v.mem_of_ord_nonneg hf h.ge⟩ :
      v.toValuationSubring)
      ≠ 0 :=
  ((v.isUnit_mk_of_ord_eq_zero hf h).map (residue v.toValuationSubring)).ne_zero

theorem evalAt_ne_zero {K F : Type*} [Field K] [Field F]
  [Algebra K F] (v : Place K F) (hv : v.IsRational) {f : F} (hf : f ≠ 0) (h : v.ord f = 0) :
  v.evalAt f ≠ 0 :=
  ((v.isUnit_mk_of_ord_eq_zero hf h).map (v.regularEvaluation hv)).ne_zero

theorem ord_eq_zero_of_evalAt_ne_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {f : F}
    (h : v.evalAt f ≠ 0) : v.ord f = 0 := by
  classical
  rcases lt_trichotomy (v.ord f) 0 with neg | eq | pos
  · have pole : f ∉ v.toValuationSubring := fun hf => neg.not_ge (v.ord_nonneg_of_mem hf)
    exact (h (by rw [evalAt, dite_eq_right pole])).elim
  · exact eq
  · have mem := v.integral_iff_order.mpr pos.le
    have gone := (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos mem).mpr (.inr pos)
    exact (h ((v.regularEvaluation_eq_zero hv _).mpr gone)).elim

private theorem map_unit_power {R L : Type*} [CommRing R] [Field L] (φ : R →+* L)
    (u : Rˣ) (n : ℤ) : φ ((u ^ n : Rˣ) : R) = φ (u : R) ^ n := by
  let m := Units.map φ.toMonoidHom
  change ((m (u ^ n) : Lˣ) : L) = ((m u : Lˣ) : L) ^ n
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

theorem evalAt_zpow {K F : Type*} [Field K] [Field F] [Algebra K F]
  (v : Place K F) (hv : v.IsRational) {f : F} (hf : f ≠ 0) (h : v.ord f = 0) (n : ℤ) : v.evalAt
  (f ^ n) = v.evalAt f ^ n := by
  let u := (v.isUnit_mk_of_ord_eq_zero hf h).unit
  have val : v.toValuationSubring.subtype (u : v.toValuationSubring) = f :=
    congrArg Subtype.val (v.isUnit_mk_of_ord_eq_zero hf h).unit_spec
  rw [← val, ← map_unit_power v.toValuationSubring.subtype u n]
  exact map_unit_power (v.regularEvaluation hv) u n

theorem evalAt_inv {K F : Type*} [Field K] [Field F] [Algebra K F]
  (v : Place K F) (hv : v.IsRational) {f : F} (hf : f ≠ 0) (h : v.ord f = 0) : v.evalAt f⁻¹ =
  (v.evalAt f)⁻¹ := by
  simpa only [zpow_neg_one] using v.evalAt_zpow hv hf h (-1)

theorem deg_eq_one_iff_surjective_algebraMap_residueField {K F :
  Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) :
    v.deg = 1 ↔ Function.Surjective (algebraMap K v.ResidueField) := by
  constructor
  · intro degree
    exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (show Module.finrank K v.ResidueField = 1 from degree)).surjective
  · intro onto
    exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨v.algebraMap_residueField_injective, onto⟩

theorem isRational_iff_deg_eq_one {K F : Type*} [Field K] [Field F]
  [Algebra K F] (v : Place K F) : v.IsRational ↔ v.deg = 1 :=
  v.deg_eq_one_iff_surjective_algebraMap_residueField.symm

theorem deg_eq_one_of_isRational {v : Place K F} (hv : v.IsRational) : v.deg = 1 :=
  v.isRational_iff_deg_eq_one.mp hv

theorem exists_sub_algebraMap_mem_maximalIdeal {K F : Type*} [Field K] [Field F]
    [Algebra K F] (u : AlgebraicCurve.Place K F) (hdeg : u.deg = 1) (b : u.toValuationSubring) :
    ∃ c : K, b - algebraMap K u.toValuationSubring c
      ∈ IsLocalRing.maximalIdeal u.toValuationSubring := by
  obtain ⟨c, hc⟩ := u.isRational_iff_deg_eq_one.mpr hdeg (residue _ b)
  refine ⟨c, ?_⟩
  rw [← residue_eq_zero_iff, map_sub]
  apply sub_eq_zero.mpr
  exact hc.symm

theorem exists_sub_algebraMap_mem_nonunits_of_isAlgClosed
    {κ' : Type*} [Field κ'] [IsAlgClosed κ'] {F' : Type*} [Field F'] [Algebra κ' F']
    (P' : Place κ' F') [P'.FiniteResidue]
    (x : F') (hx : x ∈ P'.toValuationSubring) :
    ∃ c : κ', x - algebraMap κ' F' c ∈ P'.toValuationSubring.nonunits := by
  have : Module.Finite κ' P'.ResidueField := Place.FiniteResidue.finite
  have : Algebra.IsIntegral κ' P'.ResidueField := Algebra.IsIntegral.of_finite κ' _
  have degree : P'.deg = 1 := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := κ') (K := P'.ResidueField))
  obtain ⟨c, hc⟩ := P'.exists_sub_algebraMap_mem_maximalIdeal degree ⟨x, hx⟩
  refine ⟨c, ?_⟩
  change ((⟨x, hx⟩ - algebraMap κ' P'.toValuationSubring c : P'.toValuationSubring) : F') ∈
    P'.toValuationSubring.nonunits
  exact P'.toValuationSubring.coe_mem_nonunits_iff.mpr hc

end Place

namespace Divisor

/-- Multiply the evaluations with their signed multiplicities. -/
def evalFun (f : F) (D : Divisor K F) : K :=
  D.prod fun v n => v.evalAt f ^ n

theorem evalFun_def (f : F) (D : Divisor K F) :
    evalFun f D = ∏ v ∈ D.support, v.evalAt f ^ D v := rfl

@[simp]
theorem evalFun_zero (f : F) : evalFun f (0 : Divisor K F) = 1 := by
  rw [evalFun_def, Finsupp.support_zero, Finset.prod_empty]

theorem evalFun_single (f : F) (v : Place K F) (n : ℤ) :
    evalFun f (Finsupp.single v n) = v.evalAt f ^ n :=
  Finsupp.prod_single_index (a := v) (b := n)
    (h := fun w m => w.evalAt f ^ m) (zpow_zero _)

/-- Outside the support the extra factors are one, including at poles. -/
theorem evalFun_on_superset (f : F) (D : Divisor K F) {S : Finset (Place K F)}
    (hs : D.support ⊆ S) : evalFun f D = ∏ v ∈ S, v.evalAt f ^ D v :=
  Finsupp.prod_of_support_subset D hs (fun v n => v.evalAt f ^ n) (fun _ _ => zpow_zero _)

theorem evalFun_ne_zero {f : F} {D : Divisor K F}
    (h : ∀ v ∈ D.support, Place.evalAt v f ≠ 0) :
    evalFun f D ≠ 0 := by
  rw [evalFun_def, Finset.prod_ne_zero_iff]
  exact fun v hv => zpow_ne_zero _ (h v hv)

theorem evalFun_ne_zero_of_ord_eq_zero {f : F} {D : Divisor K F} (hf : f ≠ 0)
    (hrat : ∀ v ∈ D.support, v.IsRational) (hord : ∀ v ∈ D.support, v.ord f = 0) :
    evalFun f D ≠ 0 :=
  evalFun_ne_zero fun v hv => v.evalAt_ne_zero (hrat v hv) hf (hord v hv)

theorem evalFun_add_of_forall_ne_zero (f : F) {D E : Divisor K F}
    (hD : ∀ v ∈ D.support, Place.evalAt v f ≠ 0)
    (hE : ∀ v ∈ E.support, Place.evalAt v f ≠ 0) :
    evalFun f (D + E) = evalFun f D * evalFun f E := by
  classical
  rw [evalFun_on_superset f (D + E) Finsupp.support_add,
    evalFun_on_superset f D (Finset.subset_union_left (s₂ := E.support)),
    evalFun_on_superset f E (Finset.subset_union_right (s₁ := D.support)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v hv => ?_
  have nz := (Finset.mem_union.mp hv).elim (hD v) (hE v)
  rw [add_apply, zpow_add₀ nz]

theorem evalFun_mul_of_forall_mem {f g : F} {D : Divisor K F}
    (hrat : ∀ v ∈ D.support, Place.IsRational v)
    (hf : ∀ v ∈ D.support, f ∈ v.toValuationSubring)
    (hg : ∀ v ∈ D.support, g ∈ v.toValuationSubring) :
    evalFun (f * g) D = evalFun f D * evalFun g D := by
  rw [evalFun_def, evalFun_def, evalFun_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v hv => by
    rw [v.evalAt_mul (hrat v hv) (hf v hv) (hg v hv), mul_zpow]

theorem support_smul_subset (n : ℤ) (D : Divisor K F) :
    (n • D).support ⊆ D.support := Finsupp.support_smul

theorem evalFun_zsmul_divisor (f : F) (D : Divisor K F) (n : ℤ) :
    evalFun f (n • D) = evalFun f D ^ n := by
  rw [evalFun_on_superset f _ (support_smul_subset n D), evalFun_def, ← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro v _
  rw [show (n • D) v = n • D v from rfl, smul_eq_mul, ← zpow_mul, mul_comm]

theorem evalFun_natCast_smul_divisor (f : F) (D : Divisor K F) (n : ℕ) :
    evalFun f ((n : ℤ) • D) = evalFun f D ^ n := by
  rw [evalFun_zsmul_divisor, zpow_natCast]

theorem evalFun_zpow_left_of_ord_eq_zero {f : F} (hf : f ≠ 0) {D : Divisor K F} (n : ℤ)
    (hrat : ∀ v ∈ D.support, Place.IsRational v)
    (hord : ∀ v ∈ D.support, Place.ord v f = 0) :
    evalFun (f ^ n) D = evalFun f D ^ n := by
  rw [← evalFun_zsmul_divisor, evalFun_on_superset f _ (support_smul_subset n D), evalFun_def]
  apply Finset.prod_congr rfl
  intro v hv
  rw [v.evalAt_zpow (hrat v hv) hf (hord v hv),
    show (n • D) v = n • D v from rfl, smul_eq_mul, zpow_mul]

end Divisor

variable (K F) in
/-- The equality of divisor evaluations for two nonzero functions with disjoint divisors. -/
def WeilReciprocity : Prop :=
  ∀ (f g : F) (Df Dg : Divisor K F), f ≠ 0 → g ≠ 0 →
    (∀ v : Place K F, Df v = v.ord f) → (∀ v : Place K F, Dg v = v.ord g) →
    (∀ v : Place K F, v.ord f = 0 ∨ v.ord g = 0) →
    (∀ v ∈ Df.support, Place.IsRational v) → (∀ v ∈ Dg.support, Place.IsRational v) →
    Divisor.evalFun f Dg = Divisor.evalFun g Df

end AlgebraicCurve

end
