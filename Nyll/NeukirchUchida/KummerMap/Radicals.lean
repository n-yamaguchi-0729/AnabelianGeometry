/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Equiv

/-!
# From finite Kummer classes to radical matching

A change of primitive root introduces exactly a power prime to the exponent.
Consequently the radical condition is equivalent to an explicit condition on
the power classes, with no need to choose the same primitive root at every level.
-/

public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {n : ℕ} [NeZero n]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

theorem primitive_image (χ : rootsOfUnity n B ≃* rootsOfUnity n A)
    {r : B} (hr : IsPrimitiveRoot r n) :
    IsPrimitiveRoot (χ hr.toRootsOfUnity).val.val n := by
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.coe_submonoidClass_iff]
  refine .map_of_injective ?_ χ.injective
  rw [← IsPrimitiveRoot.coe_submonoidClass_iff, ← IsPrimitiveRoot.coe_units_iff]
  exact hr

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup

variable [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]

/-- The ambiguity of a primitive root is exactly a unit exponent on power classes. -/
theorem Equivariant.coprime_iff (hχ : Equivariant φ H χ) (x : Dˣ) (y : Fˣ) :
    (∃ a : ℕ, a.Coprime n ∧ hχ.equiv (classOf n x) ^ a = classOf n y) ↔
    ∀ u : B, u ^ n = ((x : D) : B) →
      ∃ (v : A) (r : B) (s : A), v ^ n = ((y : F) : A) ∧
        IsPrimitiveRoot r n ∧ IsPrimitiveRoot s n ∧
        ∀ g ∈ H, ∀ i : ℕ, φ g u = r ^ i * u → g v = s ^ i * v := by
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have hu₀ (u : B) (hu : u ^ n = ((x : D) : B)) : u ≠ 0 := by
    rintro rfl
    exact coe_unit_ne_zero x (hu.symm.trans (zero_pow (NeZero.ne n)))
  constructor
  · rintro ⟨a, ha, h⟩ u hu
    rw [← map_pow, ← map_pow, hχ.equiv_apply_iff, Units.val_pow_eq_pow_val,
      IntermediateField.coe_pow] at h
    have hua : (u ^ a) ^ n = ((x : D) : B) ^ a := by rw [pow_right_comm, hu]
    obtain ⟨v, hv, hp⟩ := h.of_root hχ (pow_ne_zero _ (coe_unit_ne_zero x)) hua
    obtain ⟨r, hr⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot B n
    refine ⟨v, r, _, hv, hr, (primitive_image χ hr).pow_of_coprime a ha, ?_⟩
    intro g hg i hi
    obtain ⟨ζ, he, he'⟩ := hp g hg
    have hζ : ζ = (hr.toRootsOfUnity ^ i) ^ a := by
      apply rootsOfUnity.coe_injective
      dsimp only
      apply mul_right_cancel₀ (pow_ne_zero a (hu₀ u hu))
      rw [← he, map_pow, hi, mul_pow, rootsOfUnity.coe_pow, rootsOfUnity.coe_pow]
      rfl
    rw [he', hζ, map_pow, map_pow, rootsOfUnity.coe_pow, rootsOfUnity.coe_pow, pow_right_comm]
  · intro h
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((x : D) : B) (NeZero.pos n)
    obtain ⟨v, r, s, hv, hr, hs, hact⟩ := h u hu
    obtain ⟨a, -, ha, he⟩ := (primitive_image χ hr).isPrimitiveRoot_iff.mp hs
    refine ⟨a, ha, ?_⟩
    rw [← map_pow, ← map_pow, hχ.equiv_apply_iff, Units.val_pow_eq_pow_val,
      IntermediateField.coe_pow]
    refine ⟨u ^ a, v, by rw [pow_right_comm, hu], hv, fun g hg ↦ ?_⟩
    have hfix : φ g ((x : D) : B) = ((x : D) : B) :=
      (mem_fixedField_iff _ _).mp (x : D).property (φ g) ⟨g, hg, rfl⟩
    have hpow : (φ g u / u) ^ n = 1 := by
      rw [div_pow, ← map_pow, hu, hfix, div_self (coe_unit_ne_zero x)]
    obtain ⟨i, -, hi⟩ := hr.eq_pow_of_pow_eq_one hpow
    have hgi := (div_eq_iff (hu₀ u hu)).mp hi.symm
    refine ⟨(hr.toRootsOfUnity ^ i) ^ a, ?_, ?_⟩
    · rw [map_pow, hgi, mul_pow, rootsOfUnity.coe_pow, rootsOfUnity.coe_pow]
      rfl
    · rw [hact g hg i hgi, map_pow, map_pow, rootsOfUnity.coe_pow, rootsOfUnity.coe_pow,
        pow_right_comm _ i a, he]

/-- Radical matching on units expressed solely in terms of finite Kummer maps. -/
theorem radicalMatch_iff
    (χ : ∀ n : ℕ, [NeZero n] → rootsOfUnity n B ≃* rootsOfUnity n A)
    (hχ : ∀ n : ℕ, [NeZero n] → Equivariant φ H (χ n)) (x : Dˣ) (y : Fˣ) :
    RadicalMatch φ H (x : D) (y : F) ↔ ∀ n : ℕ, [NeZero n] →
      ∃ a : ℕ, a.Coprime n ∧ (hχ n).equiv (classOf n x) ^ a = classOf n y := by
  constructor
  · intro h n _
    exact ((hχ n).coprime_iff x y).mpr (h n (NeZero.ne n))
  · intro h n hn
    have : NeZero n := ⟨hn⟩
    exact ((hχ n).coprime_iff x y).mp (h n)

end Nyll.NeukirchUchida.KummerMap
