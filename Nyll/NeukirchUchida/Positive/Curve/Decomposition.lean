/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Witness
public import Nyll.NeukirchUchida.Positive.Curve.PrimeTransport
public import Nyll.NeukirchUchida.Positive.Characteristic
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Constants

/-! # All decomposition groups of a function field from the abstract profinite group -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {U : ValuationSubring A}

include k l φ in
/-- There is a common prime characteristic, with no identification of
the fields of constants or the chosen rational subfields. -/
theorem curve_characteristic : ∃ p : ℕ, Fact p.Prime ∧ CharP K p ∧ CharP L p := by
  obtain h | ⟨p, hp, hc⟩ := CharP.exists' k
  · have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    exact False.elim (not_finite k)
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite (RatFunc l) := Infinite.of_injective _ (RatFunc.algebraMap_injective l)
  have : Infinite K := Infinite.of_injective _ (algebraMap (RatFunc k) K).injective
  have : Infinite L := Infinite.of_injective _ (algebraMap (RatFunc l) L).injective
  have := FunctionField.essFiniteType k K
  have := FunctionField.essFiniteType l L
  have hK : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have he := ringChar_eq_of_iso (k := k) (l := l) φ
  exact ⟨p, hp, hK, (ringChar.eq_iff (R := L)).mp (he.symm.trans (ringChar.eq K p))⟩

include k l in
/-- Unconditional transport of every decomposition subgroup of an
absolute Galois group of a global function field. -/
theorem curve_decomposition (hu : U ≠ ⊤) :
    ∃! W : ValuationSubring B, W ≠ ⊤ ∧
      ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L := by
  obtain ⟨p, hp, hK, hL⟩ := curve_characteristic k l φ
  obtain ⟨ℓ, hl, hℓ⟩ := Nat.exists_infinite_primes (p + 3)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hne : ℓ ≠ p := by omega
  obtain ⟨t, hi, ht, hn⟩ := curve_witness (K := K) k hne hu
  exact transport_primary k l φ (hℓ.odd_of_ne_two (by omega)) hne t hi ht hn

include k in
/-- The stabilizer separates prolongations, even over the same base place. -/
theorem curve_separation {V : ValuationSubring A} (hu : U ≠ ⊤) (hv : V ≠ ⊤)
    (h : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ g ∈ V.decompositionSubgroup K) :
    U = V :=
  (curve_decomposition k k (ContinuousMulEquiv.refl Gal(A/K)) hu).unique
    ⟨hu, fun _ ↦ Iff.rfl⟩ ⟨hv, h⟩

end Nyll.NeukirchUchida.Positive
