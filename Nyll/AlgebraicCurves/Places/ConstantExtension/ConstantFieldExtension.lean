/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Integral expansions after extension of constants

Represent integral combinations by the image of an additive map. The image
is multiplicatively closed by testing pairs of basis vectors. Localizing at
the original integral coefficients gives a subalgebra. The fraction field of
the image is computed directly from the integral generators.
-/

@[expose] public section

namespace AlgebraicCurve.Place.ConstantFieldExtension

section Basic

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem one_le_ord_of_mem_of_inv_not_mem {f : F} (_h1 : f ∈ v.toValuationSubring)
    (h2 : f⁻¹ ∉ v.toValuationSubring) : 1 ≤ v.ord f := by
  rw [v.integral_iff_order, v.ord_inv] at h2
  omega

theorem ord_algebraMap_eq_zero {L : Type*} [Field L] [Algebra F L] {K' : Type*} [Field K']
    [Algebra K' L] (w : Place K' L) {f : F}
    (h1 : algebraMap F L f ∈ w.toValuationSubring)
    (h2 : algebraMap F L f⁻¹ ∈ w.toValuationSubring) : w.ord (algebraMap F L f) = 0 := by
  rw [map_inv₀, w.integral_iff_order, w.ord_inv] at h2
  exact le_antisymm (neg_nonneg.mp h2) (w.ord_nonneg_of_mem h1)

end Basic

section Psi

variable {K F K' : Type*} (F' : Type*) [Field K] [Field F] [Field K'] [Field F']
  [Algebra K F] [Algebra K' F'] [Algebra K K'] [Algebra F F'] [Algebra K F']
  [IsScalarTower K K' F'] [IsScalarTower K F F']
  {ι : Type*} (B : Module.Basis ι K K') (P : Place K F)

/-- Evaluate a finitely supported family by summation over its support. -/
noncomputable def Psi : (ι →₀ P.toValuationSubring) →+ F' where
  toFun w := w.sum fun i a => algebraMap K' F' (B i) * algebraMap F F' (a : F)
  map_zero' := by rw [Finsupp.sum, Finsupp.support_zero, Finset.sum_empty]
  map_add' x y := by
    rw [Finsupp.sum_add_index' (fun i => by rw [ZeroMemClass.coe_zero, map_zero, mul_zero])
      (fun i a b => by rw [AddMemClass.coe_add, map_add, mul_add])]

omit [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F'] in
theorem Psi_apply (w : ι →₀ P.toValuationSubring) :
    Psi F' B P w = w.sum fun j o => algebraMap K' F' (B j) * algebraMap F F' (o : F) := rfl

omit [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F'] in
theorem Psi_single (j : ι) (o : P.toValuationSubring) :
    Psi F' B P (Finsupp.single j o) = algebraMap K' F' (B j) * algebraMap F F' (o : F) := by
  rw [Psi_apply, Finsupp.sum_single_index]
  rw [ZeroMemClass.coe_zero, map_zero, mul_zero]

omit [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F'] in
theorem Psi_smul (s : P.toValuationSubring) (w : ι →₀ P.toValuationSubring) :
    Psi F' B P (s • w) = algebraMap F F' (s : F) * Psi F' B P w := by
  rw [Psi_apply, Psi_apply, Finsupp.sum_smul_index
    (fun i => by rw [ZeroMemClass.coe_zero, map_zero, mul_zero])]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MulMemClass.coe_mul, map_mul, mul_left_comm]

/-- Coordinates of a constant scaled by an element of the original valuation ring. -/
noncomputable def pureW (d : K') (o : P.toValuationSubring) : ι →₀ P.toValuationSubring :=
  o • (B.repr d).mapRange (algebraMap K P.toValuationSubring) (map_zero _)

theorem Psi_pureW (d : K') (o : P.toValuationSubring) :
    Psi F' B P (pureW B P d o) = algebraMap K' F' d * algebraMap F F' (o : F) := by
  rw [pureW, Psi_smul, mul_comm]
  apply congrArg (· * algebraMap F F' (o : F))
  rw [Psi_apply, Finsupp.sum_mapRange_index
    (fun i => by rw [ZeroMemClass.coe_zero, map_zero, mul_zero])]
  have repr := congrArg (algebraMap K' F') (B.linearCombination_repr d)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at repr
  rw [Finsupp.sum]
  refine Eq.trans ?_ repr
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.coe_algebraMap, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K F F',
    ← IsScalarTower.algebraMap_apply K K' F', mul_comm]

theorem Psi_mul_mem_range (w₁ w₂ : ι →₀ P.toValuationSubring) :
    ∃ w, Psi F' B P w = Psi F' B P w₁ * Psi F' B P w₂ := by
  let R := (Psi F' B P).range
  change Psi F' B P w₁ * Psi F' B P w₂ ∈ R
  refine Finsupp.induction_linear w₁ ?_ ?_ ?_
  · rw [map_zero, zero_mul]
    exact R.zero_mem
  · intro x y hx hy
    rw [map_add, add_mul]
    exact R.add_mem hx hy
  intro i a
  refine Finsupp.induction_linear w₂ ?_ ?_ ?_
  · rw [map_zero, mul_zero]
    exact R.zero_mem
  · intro x y hx hy
    rw [map_add, mul_add]
    exact R.add_mem hx hy
  intro j b
  refine ⟨pureW B P (B i * B j) (a * b), ?_⟩
  rw [Psi_pureW, Psi_single, Psi_single, map_mul, MulMemClass.coe_mul, map_mul,
    mul_mul_mul_comm]

/-- Multiplicative closure upgrades the additive image to a subring. -/
noncomputable def rangePsi : Subring F' where
  toAddSubgroup := (Psi F' B P).range
  one_mem' := by
    refine ⟨pureW B P 1 1, ?_⟩
    rw [Psi_pureW, map_one, one_mul, OneMemClass.coe_one, map_one]
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact Psi_mul_mem_range F' B P x y

theorem mem_rangePsi_iff {y : F'} : y ∈ rangePsi F' B P ↔ ∃ w, Psi F' B P w = y := Iff.rfl

theorem algebraMap_mem_rangePsi (d : K') : algebraMap K' F' d ∈ rangePsi F' B P := by
  rw [mem_rangePsi_iff]
  exact ⟨pureW B P d 1, (Psi_pureW F' B P d 1).trans (by rw [OneMemClass.coe_one, map_one,
    mul_one])⟩

theorem algebraMap_coe_mem_rangePsi (o : P.toValuationSubring) :
    algebraMap F F' (o : F) ∈ rangePsi F' B P := by
  rw [mem_rangePsi_iff]
  exact ⟨pureW B P 1 o, (Psi_pureW F' B P 1 o).trans (by rw [map_one, one_mul])⟩

omit [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F'] in
theorem Psi_mem {S : Type*} [SetLike S F'] [SubringClass S F'] (V : S)
    (hK : ∀ d : K', algebraMap K' F' d ∈ V)
    (hO : ∀ o : P.toValuationSubring, algebraMap F F' (o : F) ∈ V)
    (w : ι →₀ P.toValuationSubring) : Psi F' B P w ∈ V := by
  refine Finsupp.induction_linear w ?_ ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro i a
    rw [Psi_single]
    exact mul_mem (hK _) (hO _)

/-- Localize the image ring at the nonzero elements of the original valuation ring. -/
noncomputable def fracPsi : Subalgebra K' F' where
  carrier := {x | ∃ s : P.toValuationSubring, (s : F) ≠ 0 ∧
    x * algebraMap F F' (s : F) ∈ rangePsi F' B P}
  zero_mem' := ⟨1, one_ne_zero, by rw [zero_mul]; exact zero_mem _⟩
  one_mem' := ⟨1, one_ne_zero, by rw [one_mul]; exact algebraMap_coe_mem_rangePsi F' B P 1⟩
  algebraMap_mem' c := ⟨1, one_ne_zero,
    mul_mem (algebraMap_mem_rangePsi F' B P c) (algebraMap_coe_mem_rangePsi F' B P 1)⟩
  mul_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
    rw [MulMemClass.coe_mul, map_mul, mul_mul_mul_comm]
    exact mul_mem hx hy
  add_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
    rw [MulMemClass.coe_mul, map_mul, add_mul, ← mul_assoc, mul_comm (algebraMap F F' (s : F)),
      ← mul_assoc]
    exact add_mem (mul_mem hx (algebraMap_coe_mem_rangePsi F' B P t))
      (mul_mem hy (algebraMap_coe_mem_rangePsi F' B P s))

theorem mem_fracPsi_iff {y : F'} : y ∈ fracPsi F' B P ↔ ∃ w, ∃ s : P.toValuationSubring,
    (s : F) ≠ 0 ∧ y * algebraMap F F' (s : F) = Psi F' B P w := by
  constructor
  · rintro ⟨s, hs, w, hw⟩
    exact ⟨w, s, hs, hw.symm⟩
  · rintro ⟨w, s, hs, hw⟩
    exact ⟨s, hs, w, hw.symm⟩

theorem algebraMap_mem_fracPsi (f : F) : algebraMap F F' f ∈ fracPsi F' B P := by
  obtain ⟨a, b, hb, eq⟩ := IsFractionRing.div_surjective (A := P.toValuationSubring) f
  have nz : (b : F) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  refine ⟨b, nz, ?_⟩
  change (a : F) / (b : F) = f at eq
  rw [← map_mul, ((div_eq_iff nz).mp eq).symm]
  exact algebraMap_coe_mem_rangePsi F' B P a

theorem exists_mul_Psi_eq (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    {z : F'} (hz : z ≠ 0) :
    ∃ w₁ w₂, Psi F' B P w₂ ≠ 0 ∧ z * Psi F' B P w₂ = Psi F' B P w₁ := by
  let S := (algebraMap F F') '' (P.toValuationSubring : Set F)
  let L := IntermediateField.adjoin K' S
  have all : IntermediateField.adjoin K' (Set.range (algebraMap F F')) ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨f, rfl⟩
    rcases P.toValuationSubring.mem_or_inv_mem f with h | h
    · exact IntermediateField.subset_adjoin K' S ⟨f, h, rfl⟩
    · have reg : algebraMap F F' f⁻¹ ∈ L :=
        IntermediateField.subset_adjoin K' S ⟨f⁻¹, h, rfl⟩
      have inv := L.inv_mem reg
      rwa [map_inv₀, inv_inv] at inv
  rw [hgen] at all
  have integral (x : F') (h : x ∈ Algebra.adjoin K' S) : x ∈ rangePsi F' B P := by
    induction h using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact algebraMap_coe_mem_rangePsi F' B P ⟨a, ha⟩
    | algebraMap c => exact algebraMap_mem_rangePsi F' B P c
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  obtain ⟨a, ha, b, hb, eq⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (show z ∈ IntermediateField.adjoin K' S from all IntermediateField.mem_top)
  have nz : b ≠ 0 := fun h => hz (by rw [eq, h, div_zero])
  obtain ⟨u, rfl⟩ := (mem_rangePsi_iff F' B P).mp (integral a ha)
  obtain ⟨v, rfl⟩ := (mem_rangePsi_iff F' B P).mp (integral b hb)
  exact ⟨u, v, nz, (eq_div_iff nz).mp eq⟩

end Psi

theorem ne_zero_and_inv_mem_of_add {L : Type*} [Field L] (V : ValuationSubring L) {a m p : L}
    (_ha : a ∈ V) (hai : a⁻¹ ∈ V) (ha0 : a ≠ 0) (hm : m ∈ V) (_hp : p ∈ V) (hpi : p⁻¹ ∉ V) :
    a + p * m ≠ 0 ∧ (a + p * m)⁻¹ ∈ V := by
  have small := V.mul_mem_nonunits (V.mem_nonunits_iff_or.mpr (Or.inr hpi)) hm
  have regular : a + p * m ∉ V.nonunits := by
    intro h
    have diff := V.nonunits.sub_mem h small
    rw [add_sub_cancel_right] at diff
    exact (V.mem_nonunits_iff_or.mp diff).elim ha0 fun bad => bad hai
  exact ⟨fun h => regular (by rw [h]; exact V.nonunits.zero_mem),
    V.inv_mem_of_not_mem_nonunits regular⟩

end AlgebraicCurve.Place.ConstantFieldExtension
