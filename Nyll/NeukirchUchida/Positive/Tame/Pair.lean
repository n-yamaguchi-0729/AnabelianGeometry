/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.GroupTest

/-! # Expanding conjugation on a pro-ℓ element -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {σ τ : G} {ℓ q : ℕ}

/-- An expanding conjugation on a pro-ℓ element. Taking a positive power
of the conjugator allows the exponent to be normalized modulo ℓ². -/
structure PowerPair (ℓ : ℕ) (σ τ : G) (q : ℕ) : Prop where
  /-- The second element has ℓ-primary order in every finite quotient. -/
  primary : IsPElement ℓ τ
  /-- There is a nonidentity element to detect. -/
  ne_one : τ ≠ 1
  /-- The exponent expands. -/
  large : 1 < q
  /-- The conjugation is trivial modulo the square of ℓ. -/
  normalized : q ≡ 1 [MOD ℓ ^ 2]
  /-- The conjugation law. -/
  conjugate : σ * τ * σ⁻¹ = τ ^ q

namespace PowerPair

/-- The test is invariant under topological group isomorphisms. -/
theorem map (h : PowerPair ℓ σ τ q) (φ : G ≃ₜ* H) : PowerPair ℓ (φ σ) (φ τ) q where
  primary := h.primary.map φ
  ne_one := (map_ne_one_iff φ φ.injective).mpr h.ne_one
  large := h.large
  normalized := h.normalized
  conjugate := by rw [← map_inv, ← map_mul, ← map_mul, h.conjugate, map_pow]

private theorem conjugate_pow (h : PowerPair ℓ σ τ q) (i : ℕ) :
    σ ^ i * τ * (σ ^ i)⁻¹ = τ ^ (q ^ i) := by
  induction i with
  | zero => simp only [pow_zero, inv_one, one_mul, mul_one, pow_one]
  | succ i ih =>
    have he : σ ^ (i + 1) * τ * (σ ^ (i + 1))⁻¹ =
        σ * (σ ^ i * τ * (σ ^ i)⁻¹) * σ⁻¹ := by
      rw [pow_succ', mul_inv_rev]
      simp only [mul_assoc]
    rw [he, ih, pow_succ' q, pow_mul, ← h.conjugate]
    exact map_pow (MulAut.conj σ) τ _

/-- The conjugator can be replaced by a positive power. -/
theorem pow_left (h : PowerPair ℓ σ τ q) {i : ℕ} (hi : i ≠ 0) :
    PowerPair ℓ (σ ^ i) τ (q ^ i) where
  primary := h.primary
  ne_one := h.ne_one
  large := one_lt_pow₀ h.large hi
  normalized := by simpa only [one_pow] using h.normalized.pow i
  conjugate := h.conjugate_pow i

/-- A positive power of the second element satisfies the same relation
as long as that power remains nonidentity. -/
theorem pow_right (h : PowerPair ℓ σ τ q) {i : ℕ} (hi : τ ^ i ≠ 1) :
    PowerPair ℓ σ (τ ^ i) q where
  primary := h.primary.pow i
  ne_one := hi
  large := h.large
  normalized := h.normalized
  conjugate := by
    rw [pow_right_comm, ← h.conjugate]
    exact map_pow (MulAut.conj σ) τ _

/-- The congruence giving commutation on the radicals of the Steinberg relation. -/
theorem congruence (h : PowerPair ℓ σ τ q) : PowerCongruence σ τ 1 (ℓ ^ 2) :=
  (PowerCongruence.of_eq h.conjugate).reduce dvd_rfl h.normalized

end PowerPair

end Nyll.NeukirchUchida.Positive
