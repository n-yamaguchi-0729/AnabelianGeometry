/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Weights

/-! # Inertia from fixed unit radicals -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic IsLocalRing
open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {τ : Gal(A/K)}
    {U : ValuationSubring A} {ℓ : ℕ}

private theorem stabilizes (h : ∀ x ∈ U, U.valuation (τ x - x) < 1) :
    τ ∈ U.decompositionSubgroup K := by
  have he (x : A) : τ x ∈ U ↔ x ∈ U := by
    constructor
    · intro ht
      by_contra hn
      have hx : x⁻¹ ∈ U.nonunits := U.inv_mem_nonunits_iff.mpr (Or.inr hn)
      have hu := U.valuation.map_add_lt (h _ (U.nonunits_subset hx)) (U.mem_nonunits_iff.mp hx)
      rw [sub_add_cancel, map_inv₀, ← U.mem_nonunits_iff, U.inv_mem_nonunits_iff] at hu
      exact hn ((map_eq_zero τ).mp (hu.resolve_right (not_not.mpr ht)) ▸ U.zero_mem)
    intro hx
    have hu := U.valuation.map_add_le (h _ hx).le ((U.valuation_le_one_iff x).mpr hx)
    rwa [sub_add_cancel, U.valuation_le_one_iff] at hu
  apply MulAction.mem_stabilizer_iff.mpr
  apply SetLike.ext
  intro y
  obtain ⟨x, rfl⟩ := τ.surjective y
  exact ValuationSubring.smul_mem_pointwise_smul_iff.trans (he x).symm

/-- Small differences give an inertia element even over an imperfect base. -/
theorem inertia_of_difference (h : ∀ x ∈ U, U.valuation (τ x - x) < 1) :
    ∃ t ∈ U.inertiaSubgroup K, t.val = τ := by
  let t : U.decompositionSubgroup K := ⟨τ, stabilizes h⟩
  refine ⟨t, ?_, rfl⟩
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
  apply RingEquiv.ext
  intro x
  obtain ⟨a, rfl⟩ := residue_surjective x
  change t • residue U a = residue U a
  rw [← ResidueField.residue_smul, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    U.valuation_lt_one_iff]
  exact h _ a.property

/-- For an ℓ-primary element acting trivially on the cyclotomic tower,
it suffices to test ℓ-th radicals of the units of its fixed field. -/
theorem inertia_of_units [IsAlgClosure K A] [hℓ : Fact ℓ.Prime] [NeZero (ℓ : A)]
    (ht : IsPElement ℓ τ) (hf : ∀ n : ℕ, Fixes τ (ℓ ^ n))
    (h : ∀ z : A, U.valuation z = 1 → τ (z ^ ℓ) = z ^ ℓ → τ z = z) :
    ∃ t ∈ U.inertiaSubgroup K, t.val = τ := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  apply inertia_of_difference
  intro x hx
  obtain ⟨n, hn⟩ := exists_period ht x
  obtain ⟨ζ, hζ⟩ := primitive_power (ℓ := ℓ) A n
  have hn' : ((ℓ ^ n : ℕ) : A) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)
  obtain ⟨v, hv, he⟩ := cyclic_resolution hζ hn' (hf n _ hζ.pow_eq_one) hn
  rw [← hv]
  exact integral_difference h hζ (pow_ne_zero _ hℓ.out.ne_zero) he
    (by rw [hv, U.valuation_le_one_iff]; exact hx)

end Nyll.NeukirchUchida.Positive
