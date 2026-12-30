/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Equiv

/-!
# Recovering square classes from stabilizers

A square class at an open level is recognized by the subgroup fixing a square
root. This criterion has no choice of generator or coefficient isomorphism.
-/

public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {n : ℕ}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A} {u : B} {v : A}

private lemma root_eq_one_iff (ζ : rootsOfUnity n A) :
    ζ.val.val = 1 ↔ ζ = 1 :=
  rootsOfUnity.coe_injective.eq_iff (a := ζ) (b := 1)

/-- Matching nonzero radicals have corresponding stabilizers. -/
theorem Pair.fixed_iff (h : Pair φ H χ u v) (hu : u ≠ 0) (hv : v ≠ 0)
    {g : Gal(A/K)} (hg : g ∈ H) : φ g u = u ↔ g v = v := by
  obtain ⟨ζ, h₁, h₂⟩ := h g hg
  rw [h₁, h₂, mul_eq_right₀ hu, mul_eq_right₀ hv, root_eq_one_iff, root_eq_one_iff,
    map_eq_one_iff χ χ.injective]

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup

/-- The induced map on square classes is characterized by equality of the
stabilizers of any chosen square roots, including for the trivial class. -/
theorem squareEquiv_apply_iff [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    (x : Dˣ) (y : Fˣ) (hu : u ^ 2 = ((x : D) : B)) (hv : v ^ 2 = ((y : F) : A)) :
    squareEquiv φ H (classOf 2 x) = classOf 2 y ↔
      ∀ g ∈ H, φ g u = u ↔ g v = v := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  let χ := squareRoots B A
  have hχ := equivariant_two φ H χ
  have hu₀ : u ≠ 0 := fun h ↦ coe_unit_ne_zero x (by rw [← hu, h, zero_pow two_ne_zero])
  have hv₀ : v ≠ 0 := fun h ↦ coe_unit_ne_zero y (by rw [← hv, h, zero_pow two_ne_zero])
  refine (hχ.equiv_apply_iff x y).trans ⟨?_, ?_⟩
  · intro h g hg
    obtain ⟨w, hw, hp⟩ := h.of_root hχ (coe_unit_ne_zero x) hu
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans hv.symm) with rfl | rfl
    · exact hp.fixed_iff hu₀ hv₀ hg
    · simpa only [map_neg, neg_inj] using hp.fixed_iff hu₀ (neg_ne_zero.mpr hv₀) hg
  · intro h
    refine ⟨u, v, hu, hv, fun g hg ↦ ?_⟩
    have hgu : φ g (u ^ 2) = u ^ 2 := by
      rw [hu]
      exact (mem_fixedField_iff _ _).mp (x : D).property (φ g) ⟨g, hg, rfl⟩
    have hgv : (g v) ^ 2 = v ^ 2 := by
      rw [← map_pow, hv]
      exact (mem_fixedField_iff _ _).mp (y : F).property g hg
    let ζ : rootsOfUnity 2 B := rootsOfUnity.mkOfPowEq (φ g u / u) (by
      rw [div_pow, ← map_pow, hgu, div_self (pow_ne_zero _ hu₀)])
    have hζ : φ g u = ζ.val.val * u := (div_mul_cancel₀ _ hu₀).symm
    refine ⟨ζ, hζ, ?_⟩
    have he : g v = v ↔ (χ ζ).val.val = 1 := by
      rw [← h g hg, hζ, mul_eq_right₀ hu₀, root_eq_one_iff, root_eq_one_iff,
        map_eq_one_iff χ χ.injective]
    rcases sq_eq_one_iff.mp ((mem_rootsOfUnity' _ _).mp (χ ζ).property) with hc | hc
    · rw [hc, one_mul]
      exact he.mpr hc
    · by_cases hg' : g v = v
      · rw [he.mp hg', one_mul, hg']
      · rw [hc, neg_one_mul]
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp hgv).resolve_left hg'

end Nyll.NeukirchUchida.KummerMap
