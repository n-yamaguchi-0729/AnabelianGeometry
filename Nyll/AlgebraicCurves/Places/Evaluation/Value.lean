/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Group.Prod
import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-! # The subring of pairs with matching residues -/

@[expose] public section

noncomputable section

open IsLocalRing

namespace AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem residue_algebraMap (c : K) :
    residue v.toValuationSubring (algebraMap K v.toValuationSubring c)
      = algebraMap K v.ResidueField c :=
  (IsScalarTower.algebraMap_apply K v.toValuationSubring v.ResidueField c).symm

/-- The pullback of the residue map and the constant field inside the product.
The second coordinate records a base-field value even at nonrational places. -/
def valueGraph : Subring (F × K) where
  carrier := {p | ∃ m : p.1 ∈ v.toValuationSubring,
    residue v.toValuationSubring ⟨p.1, m⟩ = algebraMap K v.ResidueField p.2}
  one_mem' := ⟨one_mem _,
    (map_one (residue v.toValuationSubring)).trans (map_one (algebraMap K v.ResidueField)).symm⟩
  zero_mem' := ⟨zero_mem _,
    (map_zero (residue v.toValuationSubring)).trans (map_zero (algebraMap K v.ResidueField)).symm⟩
  add_mem' := by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨add_mem hx hy, ?_⟩
    exact (map_add (residue v.toValuationSubring) ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· + ·) ex ey).trans (map_add (algebraMap K v.ResidueField) a b).symm)
  neg_mem' := by
    rintro ⟨x, a⟩ ⟨hx, ex⟩
    refine ⟨neg_mem hx, ?_⟩
    exact (map_neg (residue v.toValuationSubring) ⟨x, hx⟩).trans
      ((congrArg Neg.neg ex).trans (map_neg (algebraMap K v.ResidueField) a).symm)
  mul_mem' := by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨mul_mem hx hy, ?_⟩
    exact (map_mul (residue v.toValuationSubring) ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· * ·) ex ey).trans (map_mul (algebraMap K v.ResidueField) a b).symm)

/-- Membership in the graph of residue values. -/
def HasValue (g : F) (a : K) : Prop := (g, a) ∈ v.valueGraph

theorem hasValue_iff (g : F) (a : K) :
    v.HasValue g a ↔ ∃ h : g ∈ v.toValuationSubring,
      residue v.toValuationSubring ⟨g, h⟩ = algebraMap K v.ResidueField a := Iff.rfl

variable {v}

theorem HasValue.mem {g : F} {a : K} (h : v.HasValue g a) : g ∈ v.toValuationSubring :=
  ((v.hasValue_iff g a).mp h).choose

theorem HasValue.residue_eq {g : F} {a : K} (h : v.HasValue g a) :
    residue v.toValuationSubring ⟨g, h.mem⟩ = algebraMap K v.ResidueField a :=
  ((v.hasValue_iff g a).mp h).choose_spec

variable (v) in
theorem hasValue_one : v.HasValue (1 : F) 1 :=
  v.valueGraph.one_mem

variable (v) in
theorem hasValue_algebraMap (c : K) : v.HasValue (algebraMap K F c) c :=
  (v.hasValue_iff _ _).mpr ⟨v.algebraMap_mem' c, v.residue_algebraMap c⟩

variable (v) in
theorem hasValue_zero : v.HasValue (0 : F) 0 :=
  v.valueGraph.zero_mem

theorem HasValue.add {g g' : F} {a a' : K} (h : v.HasValue g a) (h' : v.HasValue g' a') :
    v.HasValue (g + g') (a + a') :=
  v.valueGraph.add_mem (show (g, a) ∈ v.valueGraph from h) (show (g', a') ∈ v.valueGraph from h')

theorem HasValue.neg {g : F} {a : K} (h : v.HasValue g a) :
    v.HasValue (-g) (-a) :=
  v.valueGraph.neg_mem (show (g, a) ∈ v.valueGraph from h)

theorem HasValue.sub {g g' : F} {a a' : K} (h : v.HasValue g a) (h' : v.HasValue g' a') :
    v.HasValue (g - g') (a - a') :=
  v.valueGraph.sub_mem (show (g, a) ∈ v.valueGraph from h) (show (g', a') ∈ v.valueGraph from h')

theorem HasValue.mul {g g' : F} {a a' : K} (h : v.HasValue g a) (h' : v.HasValue g' a') :
    v.HasValue (g * g') (a * a') :=
  v.valueGraph.mul_mem (show (g, a) ∈ v.valueGraph from h) (show (g', a') ∈ v.valueGraph from h')

theorem HasValue.pow {g : F} {a : K} (h : v.HasValue g a) (n : ℕ) :
    v.HasValue (g ^ n) (a ^ n) :=
  v.valueGraph.pow_mem (show (g, a) ∈ v.valueGraph from h) n

theorem HasValue.smul {g : F} {a : K} (h : v.HasValue g a) (c : K) :
    v.HasValue (c • g) (c * a) := by
  simpa only [Algebra.smul_def] using (v.hasValue_algebraMap c).mul h

variable (v) in
theorem hasValue_iff_vanishesAt_sub (g : F) (a : K) :
    v.HasValue g a ↔ v.VanishesAt (g - algebraMap K F a) := by
  have zero (f : F) : v.HasValue f 0 ↔ v.VanishesAt f := by
    simp only [hasValue_iff, VanishesAt, map_zero, residue_eq_zero_iff]
  rw [← zero]
  constructor
  · intro h
    simpa only [sub_self] using h.sub (v.hasValue_algebraMap a)
  · intro h
    simpa only [sub_add_cancel, zero_add] using h.add (v.hasValue_algebraMap a)

theorem hasValue_iff_mem_and_eq_or_ord_sub_pos
    {K L : Type*} [Field K] [Field L] [Algebra K L] (v : Place K L) (g : L) (c : K) :
    v.HasValue g c ↔
      g ∈ v.toValuationSubring ∧ (g = algebraMap K L c ∨ 0 < v.ord (g - algebraMap K L c)) := by
  refine ⟨fun h => ⟨h.mem, ?_⟩, fun h => ?_⟩
  · simpa only [v.hasValue_iff_vanishesAt_sub, v.vanishesAt_iff, sub_eq_zero] using h
  · rw [v.hasValue_iff_vanishesAt_sub, v.vanishesAt_iff, sub_eq_zero]
    exact h.2

theorem hasValue_smul_iff (σ : F ≃ₐ[K] F) (v : Place K F) (g : F) (a : K) :
    (σ • v).HasValue (σ g) a ↔ v.HasValue g a := by
  rw [hasValue_iff_vanishesAt_sub, hasValue_iff_vanishesAt_sub]
  conv_lhs => rw [← σ.commutes a, ← map_sub]
  rw [vanishesAt_iff, vanishesAt_iff, Place.ord_smul, map_eq_zero σ]

theorem HasValue.sum {ι : Type*} (s : Finset ι) {g : ι → F} {a : ι → K}
    (h : ∀ i ∈ s, v.HasValue (g i) (a i)) :
    v.HasValue (∑ i ∈ s, g i) (∑ i ∈ s, a i) := by
  let pairs := fun i => (g i, a i)
  have together := v.valueGraph.sum_mem (t := s) (f := pairs) h
  have split : s.sum pairs = (s.sum g, s.sum a) :=
    Prod.ext (map_sum (AddMonoidHom.fst F K) pairs s) (map_sum (AddMonoidHom.snd F K) pairs s)
  rw [split] at together
  exact together

theorem HasValue.prod {ι : Type*} (s : Finset ι) {g : ι → F} {a : ι → K}
    (h : ∀ i ∈ s, v.HasValue (g i) (a i)) :
    v.HasValue (∏ i ∈ s, g i) (∏ i ∈ s, a i) := by
  let pairs := fun i => (g i, a i)
  have together := v.valueGraph.prod_mem (t := s) (f := pairs) h
  have split : s.prod pairs = (s.prod g, s.prod a) :=
    Prod.ext (map_prod (MonoidHom.fst F K) pairs s) (map_prod (MonoidHom.snd F K) pairs s)
  rw [split] at together
  exact together

theorem HasValue.unique {g : F} {a a' : K} (h : v.HasValue g a) (h' : v.HasValue g a') :
    a = a' :=
  v.algebraMap_residueField_injective (h.residue_eq.symm.trans h'.residue_eq)

theorem HasValue.ne_zero {g : F} {a : K} (h : v.HasValue g a) (ha : a ≠ 0) : g ≠ 0 := by
  rintro rfl
  exact ha (h.unique v.hasValue_zero)

theorem HasValue.isUnit {g : F} {a : K} (h : v.HasValue g a) (ha : a ≠ 0) :
    IsUnit (⟨g, h.mem⟩ : v.toValuationSubring) :=
  (residue_ne_zero_iff_isUnit _).mp (h.residue_eq.trans_ne
    ((map_ne_zero_iff _ v.algebraMap_residueField_injective).mpr ha))

theorem HasValue.ord_eq_zero {g : F} {a : K} (h : v.HasValue g a) (ha : a ≠ 0) : v.ord g = 0 := by
  have nozero := (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos h.mem).not.mp
    (show (⟨g, h.mem⟩ : v.toValuationSubring) ∉ maximalIdeal v.toValuationSubring by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact h.isUnit ha)
  exact le_antisymm (le_of_not_gt fun pos => nozero (.inr pos)) (v.ord_nonneg_of_mem h.mem)

theorem HasValue.inv {g : F} {a : K} (h : v.HasValue g a) (ha : a ≠ 0) :
    v.HasValue g⁻¹ a⁻¹ := by
  let u := (h.isUnit ha).unit
  have hu : (u : v.toValuationSubring) = ⟨g, h.mem⟩ := (h.isUnit ha).unit_spec
  have inverse : v.toValuationSubring.subtype (↑(u⁻¹) : v.toValuationSubring) = g⁻¹ := by
    rewrite [map_units_inv, hu]
    rfl
  rw [← inverse, v.hasValue_iff]
  refine ⟨(↑(u⁻¹) : v.toValuationSubring).property, ?_⟩
  change residue v.toValuationSubring (↑(u⁻¹) : v.toValuationSubring) = _
  rw [map_units_inv, hu, h.residue_eq, map_inv₀]

theorem HasValue.zpow {g : F} {a : K} (h : v.HasValue g a) (ha : a ≠ 0) (n : ℤ) :
    v.HasValue (g ^ n) (a ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa only [zpow_natCast] using h.pow m
  · simpa only [zpow_neg, zpow_natCast, inv_pow] using (h.inv ha).pow m

variable (v) in
theorem exists_isUnit_of_ord_eq_zero {f : F} (hf : f ≠ 0) (h : v.ord f = 0) :
    ∃ hm : f ∈ v.toValuationSubring, IsUnit (⟨f, hm⟩ : v.toValuationSubring) :=
  ⟨v.mem_of_ord_nonneg hf h.ge, v.isUnit_mk_of_ord_eq_zero hf h⟩

variable (v) in
theorem exists_hasValue_of_surjective (hv : Function.Surjective (algebraMap K v.ResidueField))
    {g : F} (hg : g ∈ v.toValuationSubring) :
    ∃ a : K, v.HasValue g a ∧ (IsUnit (⟨g, hg⟩ : v.toValuationSubring) → a ≠ 0) := by
  refine ⟨v.evalAt g, ⟨hg, (v.algebraMap_evalAt hv hg).symm⟩, fun unit => ?_⟩
  exact (unit.map (v.regularEvaluation hv)).ne_zero

end AlgebraicCurve.Place

end
