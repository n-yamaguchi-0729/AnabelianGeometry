/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.InertiaTransport
public import Nyll.NeukirchUchida.Horizontal.IndependentValues

/-!
# Dyadic radicals fixed by transported inertia

At a full-rank place the subgroup of elements with unramified dyadic
radicals recovers the valuation units under a single inertia inclusion.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField KummerMap

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A} {W : ValuationSubring B}
    (H : OpenSubgroup Gal(A/K))

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField φ H
local notation "V" => U.comap (algebraMap F A)
local notation "T" => W.comap (algebraMap D B)

/-- Inertia fixes all dyadic radicals of units fixed at the given level. -/
def SendsDyadic (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (U : ValuationSubring A)
    (W : ValuationSubring B) : Prop :=
  ∀ g ∈ U.inertiaSubgroup K, ∀ (n : ℕ) (u : B), W.valuation u = 1 →
    φ g.val (u ^ 2 ^ n) = u ^ 2 ^ n → φ g.val u = u

/-- Trivial action on all dyadic radicals of an element, tested at one level. -/
def FixedRadicals (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (U : ValuationSubring A)
    (H : OpenSubgroup Gal(A/K)) (b : B) : Prop :=
  ∀ (n : ℕ) (u : B), u ^ 2 ^ n = b →
    ∀ g ∈ U.inertiaSubgroup K, g.val ∈ H → φ g.val u = u

variable (h : SendsDyadic φ U W)

include h in
/-- All dyadic radicals of a unit are fixed by transported inertia. -/
theorem SendsDyadic.fixedRadicals {x : Dˣ} (hx : x ∈ (T).unitGroup) :
    FixedRadicals φ U H x.val := by
  intro n u hu g hg hg'
  apply h g hg n u
  · rw [← pow_eq_one_iff_of_nonneg zero_le (by positivity : (2 : ℕ) ^ n ≠ 0), ← map_pow, hu]
    exact (W.valuation_comap_isEquiv (algebraMap D B)).eq_one_iff_eq_one.mpr hx
  rw [hu]
  exact (mem_fixedField_iff _ _).mp (x : D).property (φ g.val) ⟨_, hg', rfl⟩

variable [IsAlgClosure L B]

/-- The subgroup of elements with trivial action on every dyadic radical. -/
def radicalKernel (h : SendsDyadic φ U W) : Subgroup Dˣ where
  carrier := {x | FixedRadicals φ U H x.val}
  one_mem' := h.fixedRadicals H (T).unitGroup.one_mem
  mul_mem' {x y} hx hy := by
    intro n u hu g hg hg'
    have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq ((x : D) : B)
      (show (0 : ℕ) < 2 ^ n by positivity)
    have hv₀ : v ≠ 0 := by
      rintro rfl
      rw [zero_pow (by positivity : (2 : ℕ) ^ n ≠ 0)] at hv
      exact coe_unit_ne_zero x hv.symm
    have hq : (u / v) ^ 2 ^ n = ((y : D) : B) := by
      rw [div_pow, hu, hv]
      exact mul_div_cancel_left₀ _ (coe_unit_ne_zero x)
    have he := hy n (u / v) hq g hg hg'
    rw [map_div₀, hx n v hv g hg hg'] at he
    exact (div_left_inj₀ hv₀).mp he
  inv_mem' {x} hx := by
    intro n u hu g hg hg'
    have hi : (u⁻¹) ^ 2 ^ n = ((x : D) : B) := by
      rw [inv_pow, hu, Units.val_inv_eq_inv_val, IntermediateField.coe_inv, inv_inv]
    exact inv_injective ((map_inv₀ _ _).symm.trans (hx n _ hi g hg hg'))

/-- Taking a dyadic radical does not change the vanishing test. -/
theorem mem_radicalKernel_of_pow (x : Dˣ) (n : ℕ)
    (hx : x ^ 2 ^ n ∈ radicalKernel H h) : x ∈ radicalKernel H h := by
  intro m u hu
  apply hx (m + n) u
  rw [pow_add, pow_mul, hu]
  rfl

variable [CharZero K] [CharZero L] [IsAlgClosure K A]
    [CharZero (ResidueField U)] {ι : Type*} [Fintype ι]

/-- Independence modulo squares persists modulo the entire radical kernel. -/
theorem SendsDyadic.independent {x : ι → Fˣ} (hx : SquareIndependent V x) :
    ∃ y : ι → Dˣ, ∀ e : ι → ℤ, (∏ i, y i ^ e i) ∈ radicalKernel H h → ∀ i, 2 ∣ e i := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  let q := equivariant_two φ H (squareRoots B A)
  choose y hy using fun i ↦ q.exists_preimage (x i)
  refine ⟨y, fun e he ↦ ?_⟩
  have hp : q.equiv (classOf 2 (∏ i, y i ^ e i)) = classOf 2 (∏ i, x i ^ e i) := by
    simp only [map_prod, map_zpow, fun i ↦ (q.equiv_apply_iff _ _).mpr (hy i)]
  obtain ⟨u, v, hu, hv, hpair⟩ := (q.equiv_apply_iff _ _).mp hp
  have hu₀ : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hu
    exact coe_unit_ne_zero _ hu.symm
  suffices ∀ g ∈ U.inertiaSubgroup F, g.val v = v by
    obtain ⟨a, ha⟩ := unit_rep_of_inertia F U (∏ i, x i ^ e i) hv this
    exact hx _ a ha
  intro g hg
  let t : U.decompositionSubgroup K := ⟨g.val.restrictScalars K, g.property⟩
  have ht : t ∈ U.inertiaSubgroup K := by
    rw [← residueAction_ker, MonoidHom.mem_ker, AlgEquiv.ext_iff] at hg ⊢
    exact hg
  obtain ⟨ζ, h₁, h₂⟩ := hpair _ (restrict_mem H g.val)
  have hf := he 1 u hu t ht (restrict_mem H g.val)
  have hz : ζ = 1 := rootsOfUnity.coe_injective
    (mul_right_cancel₀ hu₀ (h₁.symm.trans (hf.trans (one_mul _).symm)))
  rw [hz, map_one] at h₂
  exact h₂.trans (one_mul _)

end Nyll.NeukirchUchida.Horizontal
