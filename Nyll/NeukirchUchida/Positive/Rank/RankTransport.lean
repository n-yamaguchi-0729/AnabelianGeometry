/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.KummerFamilies
public import Nyll.NeukirchUchida.Positive.Rank.InertiaRadical
public import Nyll.NeukirchUchida.Positive.Rank.InertiaUnits
public import Nyll.NeukirchUchida.Positive.Rank.FlagValues

/-! # Transport of independent values of arbitrary rank with finite residue -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

universe u

variable {K A : Type u} {L B : Type*} [Field K] [Field A] [Field L] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ζ : K} {ξ : L} {U : ValuationSubring A}

/-- A prime radical fixed by inertia has value represented in the
ground field, provided the characteristic does not divide the prime. -/
theorem unit_representative [NeZero (ℓ : K)] (hζ : IsPrimitiveRoot ζ ℓ)
    {x : Kˣ} {u : A} (hu : u ^ ℓ = algebraMap K A x)
    (h : ∀ s ∈ U.inertiaSubgroup K, s.val u = u) :
    ∃ c : Kˣ, x * c ^ ℓ ∈ (U.comap (algebraMap K A)).unitGroup := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have he : ∃ b : K, U.valuation (algebraMap K A (b ^ ℓ)) = U.valuation (algebraMap K A x) := by
    by_contra! hn
    obtain ⟨s, hs, _, hm⟩ := primary_moves_radical hζ hn hu
    exact hm (h s hs)
  obtain ⟨b, hb⟩ := he
  have hb₀ : b ≠ 0 := by
    intro e
    rw [e, zero_pow hℓ.out.ne_zero, map_zero, map_zero] at hb
    exact U.valuation.ne_zero_iff.mpr ((map_ne_zero _).mpr x.ne_zero) hb.symm
  refine ⟨(Units.mk0 b hb₀)⁻¹, ?_⟩
  rw [ValuationSubring.mem_unitGroup_iff]
  apply (U.valuation_comap_isEquiv (algebraMap K A)).eq_one_iff_eq_one.mp
  change U.valuation (algebraMap K A (↑(x * (Units.mk0 b hb₀)⁻¹ ^ ℓ) : K)) = 1
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
    inv_pow, ← div_eq_mul_inv, map_div₀, map_div₀, hb]
  exact div_self (U.valuation.ne_zero_iff.mpr ((map_ne_zero _).mpr x.ne_zero))

variable {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime] [CharP K p] [CharP L q]
    [Finite (ResidueField (U.comap (algebraMap K A)))]

/-- Under an absolute group isomorphism, a family of independent
values modulo a prime at a valuation with finite residue field gives
a family of the same size at a single target valuation. -/
theorem independent_values_transport (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ)
    (h₁ : ℓ ≠ p) (h₂ : ℓ ≠ q) (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    {d : ℕ} {a : Fin d → Kˣ}
    (ha : IndependentValuesMod (U.comap (algebraMap K A)) ℓ a) :
    ∃ W : ValuationSubring L, ∃ b : Fin d → Lˣ, IndependentValuesMod W ℓ b := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have := neZero_cast K ((Nat.coprime_primes hp.out hℓ.out).mpr h₁.symm)
  obtain ⟨W, hw⟩ := transport_inertia_units (U := U) φ ho h₁ h₂
    (fixed_coordinates (A := B) hξ).2
  obtain ⟨u, v, b, hu, hv, he⟩ := transport_monomials φ hζ hξ a
  refine ⟨W, b, fun e c hc ↦ ?_⟩
  have hf (s : U.decompositionSubgroup K) (hs : s ∈ U.inertiaSubgroup K) :
      s.val (∏ i, u i ^ e i) = ∏ i, u i ^ e i := by
    let y := ∏ i, v i ^ e i
    have hy : (y * algebraMap L B c) ^ ℓ = algebraMap L B (↑((∏ i, b i ^ e i) * c ^ ℓ) : L) := by
      rw [mul_pow, monomial_power hv e, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    have h := hw _ hc _ hy s hs
    rw [map_mul, (φ s.val).commutes] at h
    exact (he s.val e).mpr (mul_right_cancel₀ ((map_ne_zero _).mpr c.ne_zero) h)
  obtain ⟨r, hr⟩ := unit_representative hζ (monomial_power hu e) hf
  exact ha e r hr

end Nyll.NeukirchUchida.Positive
