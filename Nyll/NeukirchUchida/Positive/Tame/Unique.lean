/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.PrincipalUnit
public import Nyll.NeukirchUchida.Rigid.Coarsening

/-! # Uniqueness of the invariant rank-one valuation -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic Rigid

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {τ : Gal(A/K)}
    {U V : ValuationSubring A} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

open Filter

private theorem small_norm (h : τ ∈ U.decompositionSubgroup K) {x : A}
    (hx : x ∈ U.nonunits) {m : ℕ} (hm : 0 < m) :
    (∏ i ∈ Finset.range m, (τ ^ i) x) ∈ U.nonunits := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Finset.prod_range_succ', pow_zero, AlgEquiv.one_apply, mul_comm]
  apply U.mul_mem_nonunits hx
  exact prod_mem fun i _ ↦ U.nonunits_subset
    (maps_nonunits ((U.decompositionSubgroup K).pow_mem h _) hx)

private theorem invariant_separator [Algebra.IsIntegral K A]
    (hp : IsPElement ℓ τ) (hu : IsCoatom U) (hv : IsCoatom V)
    (hs : τ ∈ U.decompositionSubgroup K) (ht : τ ∈ V.decompositionSubgroup K) (hd : U ≠ V) :
    ∃ a : A, a ≠ 0 ∧ τ a = a ∧ a ∈ U.nonunits ∧ a⁻¹ ∈ V.nonunits := by
  obtain ⟨x, hx, hx₁, hx₂⟩ := exists_small hu hv hd
  obtain ⟨n, hn⟩ := exists_period hp x
  let f (i : ℕ) := (τ ^ i) x
  have h : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  refine ⟨∏ i ∈ Finset.range (ℓ ^ n), f i,
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (map_ne_zero _).mpr hx), ?_,
    small_norm hs hx₁ h, ?_⟩
  · have e := (Finset.prod_range_succ' f (ℓ ^ n)).symm.trans
      (Finset.prod_range_succ f (ℓ ^ n))
    have he (i : ℕ) : τ (f i) = f (i + 1) := by
      unfold f
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [show f 0 = x by simp only [f, pow_zero, AlgEquiv.one_apply],
      show f (ℓ ^ n) = x from hn] at e
    rw [map_prod]
    simp_rw [he]
    exact mul_right_cancel₀ hx e
  · simpa only [map_inv₀, Finset.prod_inv_distrib, f] using small_norm ht hx₂ h

private theorem near_one {a : A} (hu : IsCoatom U) (ha : a ∈ U.nonunits)
    (hn : a ≠ 0) (c : A) : ∀ᶠ n : ℕ in atTop,
      1 - (1 + c * a ^ n) / (1 + a ^ n) ∈ U.nonunits := by
  filter_upwards [eventually_mul_pow hu ha hn (1 - c),
    eventually_mul_pow hu ha hn 1] with n h₁ h₂
  rw [one_mul] at h₂
  have he := U.valuation.map_one_add_of_lt (U.mem_nonunits_iff.mp h₂)
  have hz : 1 + a ^ n ≠ 0 := U.valuation.ne_zero_iff.mp (he.trans_ne one_ne_zero)
  rw [show 1 - (1 + c * a ^ n) / (1 + a ^ n) = ((1 - c) * a ^ n) / (1 + a ^ n) by
    field_simp; ring, U.mem_nonunits_iff, map_div₀, he, div_one]
  exact U.mem_nonunits_iff.mp h₁

/-- An invariant rank-one valuation is unique for every pro-ℓ element
moving an ℓ-th root of a fixed element. -/
theorem unique_rank_one [IsAlgClosure K A] {p : ℕ} [Fact p.Prime] [CharP A p]
    (hne : ℓ ≠ p) (hp : IsPElement ℓ τ) (hu : IsCoatom U) (hv : IsCoatom V)
    (hs : τ ∈ U.decompositionSubgroup K) (ht : τ ∈ V.decompositionSubgroup K)
    {u : A} (he : τ (u ^ ℓ) = u ^ ℓ) (hm : τ u ≠ u) : U = V := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  by_contra hd
  have hx : u ≠ 0 := fun e ↦ hm (by rw [e, map_zero])
  obtain ⟨a, ha, hf, h₁, h₂⟩ := invariant_separator hp hu hv hs ht hd
  obtain ⟨n, hn, hn'⟩ := ((near_one hu h₁ ha (u ^ ℓ)).and
    (near_one hv h₂ (inv_ne_zero ha) (u ^ ℓ)⁻¹)).exists
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((1 + u ^ ℓ * a ^ n) / (1 + a ^ n)) hℓ.out.pos
  have hs' : τ (w ^ ℓ) = w ^ ℓ := by
    rw [hw, map_div₀, map_add, map_add, map_one, map_mul, he, map_pow, hf]
  have hz := hp.fixes_prime hℓ.out
  have htw := fixes_near_one hs hz (cast_not_small hne) hs' (by rwa [hw])
  have hw' : (w / u) ^ ℓ = (1 + (u ^ ℓ)⁻¹ * a⁻¹ ^ n) / (1 + a⁻¹ ^ n) := by
    have hi (c : A) (hc : c ≠ 0) : 1 + c⁻¹ = (1 + c) / c := by
      rw [add_div, div_self hc, one_div, add_comm]
    rw [div_pow, hw, inv_pow, ← mul_inv, hi _ (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ ha)),
      hi _ (pow_ne_zero _ ha), div_div_div_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]
  have ht' : τ ((w / u) ^ ℓ) = (w / u) ^ ℓ := by
    rw [div_pow, map_div₀, hs', he]
  have htw' := fixes_near_one ht hz (cast_not_small hne) ht' (by rwa [hw'])
  have hw₀ : w ≠ 0 := by
    rintro rfl
    rw [← hw, zero_pow hℓ.out.ne_zero, sub_zero, U.mem_nonunits_iff, map_one] at hn
    exact lt_irrefl _ hn
  rw [map_div₀, htw, div_eq_div_iff ((map_ne_zero τ).mpr hx) hx] at htw'
  exact hm (mul_left_cancel₀ hw₀ htw'.symm)

variable [IsAlgClosure K A] {p : ℕ} [Fact p.Prime] [CharP A p]

/-- The second element of an expanding pair determines at most one
rank-one valuation even when the valuation is tested by decomposition alone. -/
theorem unique_of_tower (hne : ℓ ≠ p) (hp : IsPElement ℓ τ) (hn : τ ≠ 1)
    (hf : ∀ n : ℕ, Fixes τ (ℓ ^ n)) (hu : IsCoatom U) (hv : IsCoatom V)
    (hs : τ ∈ U.decompositionSubgroup K) (ht : τ ∈ V.decompositionSubgroup K) : U = V := by
  have : NeZero (ℓ : A) := ⟨fun he ↦ hne
    ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hℓ.out).mp
      ((CharP.cast_eq_zero_iff A p ℓ).mp he)).symm⟩
  obtain ⟨u, he, hm⟩ := moved_radical hp hf hn
  exact unique_rank_one hne hp hu hv hs ht he hm

end Nyll.NeukirchUchida.Positive
