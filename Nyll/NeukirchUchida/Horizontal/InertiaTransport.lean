/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.InertiaCriterion
public import Nyll.NeukirchUchida.Horizontal.Decomposition
public import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-!
# Transport of power classes by inertia

A single inclusion of inertia groups gives the divisibility of orders of
corresponding classes, at every exponent and throughout the finite tower.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField KummerMap WithZero

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A} {W : ValuationSubring B}

/-- One-sided transport of inertia between prolongations. -/
def SendsInertia (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (U : ValuationSubring A)
    (W : ValuationSubring B) : Prop :=
  ∀ g ∈ U.inertiaSubgroup K, ∃ t ∈ W.inertiaSubgroup L, t.val = φ g.val

private theorem inertia_restrict (E : IntermediateField K A)
    (g : U.decompositionSubgroup E) :
    g ∈ U.inertiaSubgroup E ↔
      (⟨g.val.restrictScalars K, g.property⟩ : U.decompositionSubgroup K) ∈
        U.inertiaSubgroup K := by
  rw [← residueAction_ker, ← residueAction_ker, MonoidHom.mem_ker, MonoidHom.mem_ker,
    AlgEquiv.ext_iff, AlgEquiv.ext_iff]
  rfl

variable [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    {H : OpenSubgroup Gal(A/K)} {n : ℕ} [NeZero n] {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup

omit [CharZero L] [IsAlgClosure L B] in
/-- The same inertia condition descends to corresponding finite levels. -/
theorem SendsInertia.level (h : SendsInertia φ U W) (g : U.decompositionSubgroup F)
    (hg : g ∈ U.inertiaSubgroup F) :
    ∃ t ∈ W.inertiaSubgroup D, t.val.restrictScalars L = φ (g.val.restrictScalars K) := by
  obtain ⟨t, ht, ht'⟩ := h _ ((inertia_restrict F g).mp hg)
  have hfix : t.val ∈ (D).fixingSubgroup := by
    rw [ht']
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    exact fun x hx ↦ (mem_fixedField_iff _ _).mp hx _ ⟨_, restrict_mem H g.val, rfl⟩
  let u : W.decompositionSubgroup D :=
    ⟨(D).fixingSubgroupEquiv ⟨t.val, hfix⟩, t.property⟩
  exact ⟨u, (inertia_restrict D u).mpr ht, ht'⟩

variable [CharZero (ResidueField U)] [CharZero (ResidueField W)]

/-- A class represented by a unit at the second place corresponds to
one represented by a unit at the first. -/
theorem SendsInertia.unit_rep (h : SendsInertia φ U W)
    {x : Dˣ} {y : Fˣ} (hxy : KummerMap.Rel φ H χ (x : D) (y : F))
    (hx : ∃ b : Dˣ, x * b ^ n ∈ (W.comap (algebraMap D B)).unitGroup) :
    ∃ a : Fˣ, y * a ^ n ∈ (U.comap (algebraMap F A)).unitGroup := by
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  obtain ⟨u, v, hu, hv, hp⟩ := hxy
  have hu₀ : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hu
    exact coe_unit_ne_zero x hu.symm
  have hf := (inertia_fixes_iff_unit_rep D W x hu).mpr hx
  apply unit_rep_of_inertia F U y hv
  intro g hg
  obtain ⟨t, ht, ht'⟩ := h.level g hg
  obtain ⟨ζ, h₁, h₂⟩ := hp _ (restrict_mem H g.val)
  rw [← ht'] at h₁
  have hz : ζ = 1 := rootsOfUnity.coe_injective
    (mul_right_cancel₀ hu₀ (h₁.symm.trans ((hf t ht).trans (one_mul _).symm)))
  rw [hz, map_one] at h₂
  exact h₂.trans (one_mul _)

/-- If the source element is a unit, the order of every corresponding
representative at the target divisor is divisible by the exponent. -/
theorem SendsInertia.dvd_order (h : SendsInertia φ U W)
    {x : Dˣ} {y : Fˣ} (hxy : KummerMap.Rel φ H χ (x : D) (y : F))
    (hx : W.valuation ((x : D) : B) = 1)
    {v : Valuation F ℤᵐ⁰} (hv : U.comap (algebraMap F A) = v.valuationSubring) :
    (n : ℤ) ∣ log (v y) := by
  have hunit : x ∈ (W.comap (algebraMap D B)).unitGroup :=
    (W.valuation_comap_isEquiv (algebraMap D B)).eq_one_iff_eq_one.mp hx
  obtain ⟨a, ha⟩ := h.unit_rep hxy ⟨1, by rw [one_pow, mul_one]; exact hunit⟩
  rw [hv, Valuation.mem_unitGroup_iff, Units.val_mul, Units.val_pow_eq_pow_val] at ha
  have he := congrArg log ha
  rw [map_mul, log_mul (v.ne_zero_iff.mpr y.ne_zero)
    (v.ne_zero_iff.mpr (pow_ne_zero n a.ne_zero)), map_pow, log_pow, nsmul_eq_mul, log_one] at he
  exact (dvd_add_left (dvd_mul_right _ (log (v a)))).mp (he.symm ▸ dvd_zero _)

end Nyll.NeukirchUchida.Horizontal
