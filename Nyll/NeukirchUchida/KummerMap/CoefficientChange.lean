/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Equiv

/-! # Dependence of Kummer transport on the coefficient isomorphism -/

public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {n : ℕ}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}
    {χ θ : rootsOfUnity n B ≃* rootsOfUnity n A}

/-- Changing coefficients amounts to raising all coefficient values to one
power. The exponent works uniformly over every open subgroup. -/
theorem exists_coefficient_power [NeZero n]
    (χ θ : rootsOfUnity n B ≃* rootsOfUnity n A) :
    ∃ a : ℕ, ∀ ζ, θ ζ = χ ζ ^ a := by
  obtain ⟨b, hb⟩ := MonoidHom.map_cyclic (χ.symm.trans θ).toMonoidHom
  refine ⟨(b % (n : ℤ)).toNat, fun ζ ↦ ?_⟩
  have hz : χ ζ ^ n = 1 := Subtype.ext ((mem_rootsOfUnity _ _).mp (χ ζ).property)
  have h := hb (χ ζ)
  change θ (χ.symm (χ ζ)) = χ ζ ^ b at h
  rw [χ.symm_apply_apply, zpow_eq_zpow_emod' b hz] at h
  rw [h, ← zpow_natCast,
    Int.toNat_of_nonneg (b.emod_nonneg (Int.natCast_ne_zero.mpr (NeZero.ne n)))]

/-- Raise just the second radical when changing the coefficients. -/
theorem Rel.change_coefficients {x : B} {y : A} (h : Rel φ H χ x y)
    {a : ℕ} (ha : ∀ ζ, θ ζ = χ ζ ^ a) : Rel φ H θ x (y ^ a) := by
  obtain ⟨u, v, hu, hv, hp⟩ := h
  refine ⟨u, v ^ a, hu, by rw [pow_right_comm, hv], fun g hg ↦ ?_⟩
  obtain ⟨ζ, h₁, h₂⟩ := hp g hg
  exact ⟨ζ, h₁, by rw [map_pow, h₂, mul_pow, ha, rootsOfUnity.coe_pow]⟩

variable [IsGalois K A] [IsGalois L B] [IsAlgClosure K A] [IsAlgClosure L B] [NeZero n]

/-- The comparison of coefficient maps acts by the very same power on classes. -/
theorem Equivariant.equiv_eq_pow (hχ : Equivariant φ H χ) (hθ : Equivariant φ H θ)
    {a : ℕ} (ha : ∀ ζ, θ ζ = χ ζ ^ a) (x : Classes n (imageFixedField φ H)) :
    hθ.equiv x = hχ.equiv x ^ a := by
  obtain ⟨u, rfl⟩ := classOf_surjective n x
  obtain ⟨v, hv⟩ := hχ.exists_unit u
  rw [(hχ.equiv_apply_iff u v).mpr hv, ← map_pow, hθ.equiv_apply_iff]
  rw [Units.val_pow_eq_pow_val, IntermediateField.coe_pow]
  exact hv.change_coefficients ha

/-- All coefficient choices give the same test for membership in a subgroup,
including the subgroup of classes with unit representatives at any valuation. -/
theorem Equivariant.equiv_mem_iff (hχ : Equivariant φ H χ) (hθ : Equivariant φ H θ)
    (S : Subgroup (Classes n (fixedField H.toSubgroup))) (x : Classes n (imageFixedField φ H)) :
    hχ.equiv x ∈ S ↔ hθ.equiv x ∈ S := by
  obtain ⟨a, ha⟩ := exists_coefficient_power χ θ
  obtain ⟨b, hb⟩ := exists_coefficient_power θ χ
  constructor
  · intro hx
    rw [hχ.equiv_eq_pow hθ ha]
    exact S.pow_mem hx a
  · intro hx
    rw [hθ.equiv_eq_pow hχ hb]
    exact S.pow_mem hx b

end Nyll.NeukirchUchida.KummerMap
