/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.KummerResidueRoots
public import Nyll.NeukirchUchida.KummerMap.CoefficientChange

/-! # Prime power comparisons between specialized Kummer coefficients -/

public section

namespace Nyll.NeukirchUchida

open IsLocalRing Horizontal

variable {A B : Type*} [Field A] [Field B] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- For prime exponent, two coefficient identifications differ by a power
coprime to the exponent. The trivial root group is allowed. -/
theorem KummerMap.exists_coprime_coefficient_power
    (χ θ : rootsOfUnity ℓ B ≃* rootsOfUnity ℓ A) :
    ∃ r : ℕ, r.Coprime ℓ ∧ ∀ ζ, θ ζ = χ ζ ^ r := by
  obtain ⟨r, hr⟩ := KummerMap.exists_coefficient_power χ θ
  by_cases h : ℓ ∣ r
  · obtain ⟨m, rfl⟩ := h
    have h₁ (ζ : rootsOfUnity ℓ B) : θ ζ = 1 := by
      have hz : χ ζ ^ ℓ = 1 := Subtype.ext ((mem_rootsOfUnity _ _).mp (χ ζ).property)
      rw [hr, pow_mul, hz, one_pow]
    refine ⟨1, Nat.coprime_one_left _, fun ζ ↦ ?_⟩
    obtain ⟨η, hη⟩ := θ.surjective (χ ζ)
    rw [pow_one, ← hη, h₁, h₁]
  exact ⟨r, (hℓ.out.coprime_iff_not_dvd.mpr h).symm, hr⟩

namespace Positive

variable [IsAlgClosed A] [IsAlgClosed B] (p : ℕ) [Fact p.Prime] [CharP A p] [CharP B p]
    {U : ValuationSubring A} {W : ValuationSubring B}

include p in
/-- A single exponent works for all matched radicals at this pair of
valuations. Only the coefficient and residue identifications enter. -/
theorem exists_residue_coefficient_power (e : ResidueField U ≃+* ResidueField W)
    (χ : rootsOfUnity ℓ B ≃* rootsOfUnity ℓ A) :
    ∃ r : ℕ, r.Coprime ℓ ∧ ∀ ζ,
      e (residue U (integralRoot U (χ ζ))) = residue W (integralRoot W ζ) ^ r := by
  let θ := (χ.trans (residueRoots p U ℓ)).trans (e.toMulEquiv.restrictRootsOfUnity ℓ)
  obtain ⟨r, hr, he⟩ := KummerMap.exists_coprime_coefficient_power (residueRoots p W ℓ) θ
  refine ⟨r, hr, fun ζ ↦ ?_⟩
  have h := congrArg (fun z : rootsOfUnity ℓ (ResidueField W) ↦ z.val.val) (he ζ)
  change e (residueRoots p U ℓ (χ ζ)).val.val =
    (((residueRoots p W ℓ ζ).val ^ r : (ResidueField W)ˣ) : ResidueField W) at h
  rw [Units.val_pow_eq_pow_val, residueRoots_apply, residueRoots_apply] at h
  exact h

end Positive

end Nyll.NeukirchUchida
