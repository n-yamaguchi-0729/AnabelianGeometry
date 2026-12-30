/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Ring.Subring.Pointwise
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Bezout
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Divisor classes via order vectors

The order homomorphism takes values in the full product of copies of the integers.
Intersecting its range with the finitely supported vectors defines principal divisors
without requiring a finite support axiom.
-/

@[expose] public section
noncomputable section

namespace AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- Finitely supported integer coefficients on places. -/
abbrev Divisor : Type _ := Place K F →₀ ℤ

namespace Divisor
variable {K F}

/-- Multiplication by the degree of a place. -/
def weight (v : Place K F) : ℤ →+ ℤ := AddMonoidHom.mulRight (v.deg : ℤ)

/-- The weighted sum of divisor coefficients. -/
def degree : Divisor K F →+ ℤ :=
  Finsupp.liftAddHom weight

@[simp]
theorem degree_single (v : Place K F) (n : ℤ) :
    degree (Finsupp.single v n) = n * v.deg := by
  rw [degree, Finsupp.liftAddHom_apply_single]
  rfl

/-- The subgroup of degree-zero divisors. -/
def degZero : AddSubgroup (Divisor K F) :=
  AddMonoidHom.ker degree

theorem mem_degZero {D : Divisor K F} : D ∈ degZero (K := K) (F := F) ↔ degree D = 0 :=
  Iff.rfl

/-- The orders of a function at all places. -/
def orderVector (K F : Type*) [Field K] [Field F] [Algebra K F] :
    Additive (Fˣ) →+ (Place K F → ℤ) where
  toFun u v := v.ord (u.toMul : F)
  map_zero' := funext fun v => v.ord_one
  map_add' u w := funext fun v => v.ord_mul u.toMul.ne_zero w.toMul.ne_zero

/-- Read the coefficients of a divisor as a function on places. -/
def coefficients (K F : Type*) [Field K] [Field F] [Algebra K F] :
    Divisor K F →+ (Place K F → ℤ) where
  toFun D := fun v => D v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A divisor is given by the orders of a function. -/
def IsPrincipal (D : Divisor K F) : Prop :=
  ∃ f : F, f ≠ 0 ∧ ∀ v : Place K F, D v = v.ord f

theorem principal_iff_range (D : Divisor K F) :
    IsPrincipal D ↔ coefficients K F D ∈ (orderVector K F).range := by
  constructor
  · rintro ⟨f, hf, e⟩
    exact ⟨Additive.ofMul (Units.mk0 f hf), funext fun v => (e v).symm⟩
  · rintro ⟨u, e⟩
    exact ⟨(u.toMul : F), u.toMul.ne_zero, fun v => congrFun e.symm v⟩

/-- The subgroup of principal divisors. -/
def principal : AddSubgroup (Divisor K F) :=
  ((orderVector K F).range.comap (coefficients K F)).copy
    {D | IsPrincipal D} (Set.ext fun D => principal_iff_range D)

theorem mem_principal {D : Divisor K F} :
    D ∈ principal (K := K) (F := F) ↔ IsPrincipal D :=
  Iff.rfl

end Divisor

/-- The degree axiom for the order vectors of nonzero functions. -/
class HasPrincipalDivisors : Prop where
  /-- Existence of a divisor with the prescribed orders. -/
  exists_divisor : ∀ f : F, f ≠ 0 → ∃ D : Divisor K F,
    (∀ v : Place K F, D v = v.ord f) ∧ Divisor.degree D = 0

namespace Divisor
variable {K F}

/-- Functions with the same orders differ by a constant when the kernel of the
order map consists of constants. -/
theorem exists_constant_mul_of_orders_eq
    (hconst : ∀ u : F, u ≠ 0 → (∀ v : Place K F, v.ord u = 0) → u ∈ (algebraMap K F).range)
    {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (same : ∀ v : Place K F, v.ord f = v.ord g) :
    ∃ c : K, f = algebraMap K F c * g := by
  have kernel (v : Place K F) : v.ord (f / g) = 0 := by
    rw [div_eq_mul_inv, v.ord_mul hf (inv_ne_zero hg), v.ord_inv, same v, add_neg_cancel]
  obtain ⟨c, hc⟩ := hconst (f / g) (div_ne_zero hf hg) kernel
  exact ⟨c, (div_eq_iff hg).mp hc.symm⟩

/-- Extract the orders of a prescribed power root by cancelling its exponent. -/
theorem orders_of_power_root {n : ℕ} (hn : n ≠ 0) {f g : F} {A : Divisor K F}
    (orders : ∀ v : Place K F, v.ord f = (n : ℤ) * A v) (root : f = g ^ n) :
    ∀ v : Place K F, A v = v.ord g := by
  intro v
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn)
  rw [← orders v, root, ← zpow_natCast, v.ord_zpow]

end Divisor

namespace HasPrincipalDivisors

variable {K F} [HasPrincipalDivisors K F]

/-- The order convention at zero makes the degree-zero representative unique for every input. -/
theorem existsUnique_orderDivisor (f : F) :
    ∃! D : Divisor.degZero (K := K) (F := F), ∀ v : Place K F, (D : Divisor K F) v = v.ord f := by
  classical
  let g : F := if f = 0 then 1 else f
  have nz : g ≠ 0 := by
    unfold g
    split
    · exact one_ne_zero
    · assumption
  obtain ⟨A, coeff, degree⟩ := exists_divisor (K := K) g nz
  have value (v : Place K F) : A v = v.ord f := by
    rw [coeff]
    by_cases h : f = 0
    · simp only [h, ↓reduceIte, Place.ord_one, Place.ord_zero, g]
    · simp only [g, ite_eq_right h]
  refine ⟨⟨A, Divisor.mem_degZero.mpr degree⟩, value, ?_⟩
  intro B hB
  exact Subtype.ext (Finsupp.ext fun v => (hB v).trans (value v).symm)

/-- The orders of a function have finite support. -/
theorem finite_setOf_ord_ne_zero (f : F) : {v : Place K F | v.ord f ≠ 0}.Finite := by
  obtain ⟨D, hD, _⟩ := existsUnique_orderDivisor (K := K) f
  have support : {v : Place K F | v.ord f ≠ 0} = ((D : Divisor K F).support : Set (Place K F)) := by
    ext v
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, hD v]
  rw [support]
  exact (D : Divisor K F).support.finite_toSet

/-- A function with a pole of positive degree has a zero. -/
theorem exists_ord_pos_of_ord_neg {f : F} (hf : f ≠ 0) {w : Place K F}
    (hpole : w.ord f < 0) (hw : 0 < w.deg) : ∃ v : Place K F, 0 < v.ord f := by
  classical
  obtain ⟨D, hD, hdeg⟩ := exists_divisor (K := K) f hf
  by_contra h
  simp only [not_exists, not_lt] at h
  have hnonneg (v : Place K F) : 0 ≤ (-D) v := by
    rw [neg_apply, neg_nonneg, hD]
    exact h v
  have hpos : 0 < (-D) w := by
    rw [neg_apply, neg_pos, hD]
    exact hpole
  have hmem : w ∈ (-D).support := Finsupp.mem_support_iff.mpr hpos.ne'
  have hdegpos : 0 < Divisor.degree (-D) := by
    rw [Divisor.degree, Finsupp.liftAddHom_apply, Finsupp.sum]
    change 0 < ∑ v ∈ (-D).support, (-D) v * (v.deg : ℤ)
    calc
      0 < (-D) w * (w.deg : ℤ) := mul_pos hpos (Int.natCast_pos.mpr hw)
      _ ≤ ∑ v ∈ (-D).support, (-D) v * (v.deg : ℤ) :=
        Finset.single_le_sum (fun v _ => mul_nonneg (hnonneg v) (Int.natCast_nonneg _)) hmem
  rw [map_neg, hdeg, neg_zero] at hdegpos
  exact (lt_irrefl 0) hdegpos

end HasPrincipalDivisors

/-- Principal relations within the kernel of degree. -/
abbrev degreeRelations :=
  (Divisor.principal (K := K) (F := F)).addSubgroupOf (Divisor.degZero (K := K) (F := F))

/-- Divisor classes modulo principal divisors. -/
abbrev Pic : Type _ :=
  Divisor K F ⧸ Divisor.principal (K := K) (F := F)

/-- The degree-zero Picard group. -/
abbrev Pic0 : Type _ :=
  Divisor.degZero (K := K) (F := F) ⧸ degreeRelations K F

namespace Pic0
variable {K F}

/-- The class represented by a divisor. -/
def mk (D : Divisor.degZero (K := K) (F := F)) : Pic0 K F :=
  QuotientAddGroup.mk' (degreeRelations K F) D

theorem mk_surjective : Function.Surjective (mk (K := K) (F := F)) := by
  intro x
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨D, rfl⟩

@[simp]
theorem mk_add (D E : Divisor.degZero (K := K) (F := F)) : mk (D + E) = mk D + mk E :=
  map_add (QuotientAddGroup.mk' (degreeRelations K F)) D E

@[simp]
theorem mk_zero : mk (0 : Divisor.degZero (K := K) (F := F)) = 0 :=
  map_zero (QuotientAddGroup.mk' (degreeRelations K F))

variable (K F) in
/-- The subgroup killed by the specified integer. -/
def torsion (n : ℕ) : AddSubgroup (Pic0 K F) :=
  ((n : ℤ) • AddMonoidHom.id (Pic0 K F)).ker

theorem mem_torsion {n : ℕ} {x : Pic0 K F} : x ∈ torsion K F n ↔ (n : ℤ) • x = 0 :=
  Iff.rfl

end Pic0

/-- The predicted cardinality of prime-power torsion in genus g. -/
def AbelJacobiCard (p : ℕ) (g : ℕ) : Prop :=
  ∀ n : ℕ, Nat.card (Pic0.torsion K F (p ^ n)) = p ^ (2 * g * n)

namespace Divisor
open scoped Pointwise
variable {K F}

instance : DistribMulAction (F ≃ₐ[K] F) (Divisor K F) :=
  Finsupp.comapDistribMulAction

theorem smul_def (σ : F ≃ₐ[K] F) (D : Divisor K F) :
    σ • D = Finsupp.mapDomain (σ • ·) D :=
  rfl

theorem smul_apply (σ : F ≃ₐ[K] F) (D : Divisor K F) (w : Place K F) :
    (σ • D) w = D (σ⁻¹ • w) := by
  rw [smul_def]
  simpa only [smul_inv_smul] using
    (Finsupp.mapDomain_apply_of_injective (MulAction.injective σ) D (σ⁻¹ • w))

theorem smul_apply_smul (σ : F ≃ₐ[K] F) (D : Divisor K F) (v : Place K F) :
    (σ • D) (σ • v) = D v := by
  rw [smul_apply, inv_smul_smul]

@[simp]
theorem smul_single (σ : F ≃ₐ[K] F) (v : Place K F) (n : ℤ) :
    σ • Finsupp.single v n = Finsupp.single (σ • v) n := by
  rw [smul_def, Finsupp.mapDomain_single]

theorem degree_sum (D : Divisor K F) :
    degree D = ∑ v ∈ D.support, D v * (v.deg : ℤ) := by
  rw [degree, Finsupp.liftAddHom_apply, Finsupp.sum]
  rfl

@[simp]
theorem degree_smul (σ : F ≃ₐ[K] F) (D : Divisor K F) : degree (σ • D) = degree D := by
  classical
  rw [degree_sum, degree_sum]
  symm
  refine Finset.sum_bij (fun v _ => σ • v) ?_ (fun _ _ _ _ e => MulAction.injective σ e) ?_ ?_
  · intro v hv
    rwa [Finsupp.mem_support_iff, smul_apply_smul, ← Finsupp.mem_support_iff]
  · intro w hw
    refine ⟨σ⁻¹ • w, ?_, smul_inv_smul σ w⟩
    rw [Finsupp.mem_support_iff, smul_apply] at hw
    exact Finsupp.mem_support_iff.mpr hw
  · intro v _
    rw [smul_apply_smul, Place.deg_smul]

theorem smul_mem_degZero (σ : F ≃ₐ[K] F) {D : Divisor K F}
    (hD : D ∈ degZero (K := K) (F := F)) : σ • D ∈ degZero (K := K) (F := F) :=
  mem_degZero.mpr ((degree_smul σ D).trans (mem_degZero.mp hD))

theorem smul_mem_principal (σ : F ≃ₐ[K] F) {D : Divisor K F}
    (hD : D ∈ principal (K := K) (F := F)) : σ • D ∈ principal (K := K) (F := F) := by
  obtain ⟨f, hf, e⟩ := mem_principal.mp hD
  refine mem_principal.mpr ⟨σ f, (map_ne_zero σ).mpr hf, ?_⟩
  intro w
  obtain ⟨v, rfl⟩ : ∃ v : Place K F, σ • v = w := ⟨σ⁻¹ • w, smul_inv_smul σ w⟩
  rw [smul_apply_smul, e, Place.ord_smul]

end Divisor

namespace Pic0
open scoped Pointwise
variable {K F}

/-- Scalar action on degree-zero divisors. -/
def degZeroSMulHom (σ : F ≃ₐ[K] F) :
    Divisor.degZero (K := K) (F := F) →+ Divisor.degZero (K := K) (F := F) :=
  { toFun := fun D => ⟨σ • D.val, Divisor.smul_mem_degZero σ D.property⟩
    map_zero' := Subtype.ext (smul_zero σ)
    map_add' := fun D E => Subtype.ext (smul_add σ D.val E.val) }

@[simp]
theorem coe_degZeroSMulHom (σ : F ≃ₐ[K] F) (D : Divisor.degZero (K := K) (F := F)) :
    (degZeroSMulHom σ D : Divisor K F) = σ • (D : Divisor K F) :=
  rfl

/-- The induced action on divisor classes. -/
def actionHom (σ : F ≃ₐ[K] F) : Pic0 K F →+ Pic0 K F :=
  QuotientAddGroup.map (degreeRelations K F) (degreeRelations K F) (degZeroSMulHom σ)
    (by
      intro D h
      exact Divisor.smul_mem_principal σ (D := D.val) h)

instance : SMul (F ≃ₐ[K] F) (Pic0 K F) where
  smul σ x := actionHom σ x

theorem smul_mk (σ : F ≃ₐ[K] F) (D : Divisor.degZero (K := K) (F := F)) :
    σ • (mk D) = mk (degZeroSMulHom σ D) :=
  rfl

instance : DistribMulAction (F ≃ₐ[K] F) (Pic0 K F) where
  smul_zero σ := map_zero (actionHom σ)
  smul_add σ := map_add (actionHom σ)
  one_smul x := by
    obtain ⟨D, rfl⟩ := mk_surjective x
    exact congrArg mk (show degZeroSMulHom 1 D = D from Subtype.ext (one_smul (F ≃ₐ[K] F) D.val))
  mul_smul σ τ x := by
    obtain ⟨D, rfl⟩ := mk_surjective x
    have e : degZeroSMulHom (σ * τ) D = degZeroSMulHom σ (degZeroSMulHom τ D) :=
      Subtype.ext (mul_smul σ τ D.val)
    exact congrArg mk e

end Pic0
end AlgebraicCurve
end
