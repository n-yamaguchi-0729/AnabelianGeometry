/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Splitting.Euler
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.Analysis.PSeries

/-!
# Uniform bounds for primes of higher residue degree

At most `[K : ℚ]` primes lie above any rational prime. The sum of the
weights of those of residue degree at least two is therefore bounded
as the exponent decreases to one, even after finitely many exceptions.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Filter Ideal
open scoped Topology

namespace Nyll.NeukirchUchida.Splitting

variable {K : Type*} [Field K] [NumberField K]

/-- The rational prime below a finite place. -/
def below (p : HeightOneSpectrum (𝓞 K)) := absNorm (p.asIdeal.under ℤ)

omit [NumberField K] in
theorem below_prime (p : HeightOneSpectrum (𝓞 K)) : (below p).Prime := by
  let _ : NeZero p.asIdeal := ⟨p.ne_bot⟩
  exact Nat.absNorm_under_prime _

theorem below_pow (p : HeightOneSpectrum (𝓞 K)) :
    below p ^ p.asIdeal.inertiaDeg ℤ = absNorm p.asIdeal :=
  absNorm_pow_inertiaDeg _ _

theorem card_primesOver_le (P : Ideal ℤ) [P.IsPrime] [P.IsMaximal] :
    Fintype.card (P.primesOver (𝓞 K)) ≤ Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank, ← P.sum_ramification_inertia_eq_finrank (𝓞 K),
    ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun q _ ↦
    Nat.mul_pos (ramificationIdx_pos ℤ q.val) (inertiaDeg_pos q.val ℤ)

private theorem card_fiber_le (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ)
    (hn : n ∈ S.image below) :
    (S.filter fun p ↦ below p = n).card ≤ Module.finrank ℚ K := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hn
  let P := p.asIdeal.under ℤ
  let f (q : {q // q ∈ S.filter fun q ↦ below q = below p}) :
      P.primesOver (𝓞 K) := ⟨q.val.asIdeal, q.val.isPrime, by
    rw [liesOver_iff, ← Int.ideal_span_absNorm_eq_self P,
      ← Int.ideal_span_absNorm_eq_self (q.val.asIdeal.under ℤ)]
    exact congrArg (fun m : ℕ ↦ Ideal.span ({(m : ℤ)} : Set ℤ))
      (Finset.mem_filter.mp q.property).2.symm⟩
  rw [← Fintype.card_coe]
  refine (Fintype.card_le_of_injective f ?_).trans (card_primesOver_le P)
  exact fun _ _ h ↦ Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))

theorem weight_le_half {s : ℝ} (hs : 1 < s) (p : HeightOneSpectrum (𝓞 K)) :
    weight s p.asIdeal ≤ 1 / 2 := by
  have hn : 2 ≤ (absNorm p.asIdeal : ℝ) := by
    have h1 := absNorm_eq_zero_iff.not.mpr p.ne_bot
    have h2 := absNorm_eq_one_iff.not.mpr p.isPrime.ne_top
    exact_mod_cast (show 2 ≤ absNorm p.asIdeal by omega)
  rw [weight, one_div]
  exact inv_anti₀ (by norm_num) (hn.trans (Real.self_le_rpow_of_one_le (by linarith) hs.le))

private theorem weight_le_inv_sq {s : ℝ} (hs : 1 < s) (p : HeightOneSpectrum (𝓞 K))
    (h : ¬ (absNorm p.asIdeal).Prime) : weight s p.asIdeal ≤ ((below p : ℝ) ^ 2)⁻¹ := by
  have hp := below_prime p
  have he : 2 ≤ p.asIdeal.inertiaDeg ℤ := by
    have h0 := inertiaDeg_pos p.asIdeal ℤ
    by_contra! hle
    rw [← below_pow p, show p.asIdeal.inertiaDeg ℤ = 1 by omega, pow_one] at h
    exact h hp
  have h1 : (1 : ℝ) ≤ absNorm p.asIdeal := by
    exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr p.ne_bot)
  have hn : (below p : ℝ) ^ 2 ≤ absNorm p.asIdeal := by
    exact_mod_cast (Nat.pow_le_pow_right hp.pos he).trans_eq (below_pow p)
  have hb : 0 < (below p : ℝ) := by exact_mod_cast hp.pos
  exact inv_anti₀ (by positivity) (hn.trans (Real.self_le_rpow_of_one_le h1 hs.le))

private theorem sum_le {s : ℝ} (hs : 1 < s) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (h : ∀ p ∈ S, ¬ (absNorm p.asIdeal).Prime) :
    ∑ p ∈ S, weight s p.asIdeal ≤
      Module.finrank ℚ K * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ := by
  classical
  have hf : ∀ p ∈ S, below p ∈ S.image below := fun _ ↦ Finset.mem_image_of_mem _
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  refine le_trans (b := ∑ n ∈ S.image below,
      (Module.finrank ℚ K : ℝ) * ((n : ℝ) ^ 2)⁻¹) (Finset.sum_le_sum fun n hn ↦ ?_) ?_
  · calc
      _ ≤ ∑ _p ∈ S.filter (fun p ↦ below p = n), ((n : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
        simpa only [he] using weight_le_inv_sq hs p (h p hp)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le S n hn) (by positivity)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum _ (by intros; positivity))
      (by positivity)

theorem exists_prod_lower_bound (T : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 1 < s → ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ p ∈ S, (absNorm p.asIdeal).Prime → p ∈ T) →
        c ≤ ∏ p ∈ S, (1 - weight s p.asIdeal) := by
  classical
  let C : ℝ := T.card * (1 / 2 : ℝ) + Module.finrank ℚ K * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹
  refine ⟨Real.exp (-2 * C), Real.exp_pos _, fun s hs S hS ↦ ?_⟩
  have hsum : ∑ p ∈ S, weight s p.asIdeal ≤ C := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ (absNorm p.asIdeal).Prime)]
    refine add_le_add ?_ (sum_le hs _ fun _ h ↦ (Finset.mem_filter.mp h).2)
    have hsub : S.filter (fun p ↦ (absNorm p.asIdeal).Prime) ⊆ T :=
      fun p hp ↦ (Finset.mem_filter.mp hp).elim (hS p)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ weight_nonneg _ _)).trans ?_
    simpa using Finset.sum_le_sum (s := T) (fun p _ ↦ weight_le_half hs p)
  refine (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hsum (by norm_num : (-2 : ℝ) ≤ 0))).trans ?_
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun p _ ↦ ?_
  have h := weight_le_half hs p
  rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
  nlinarith [weight_nonneg s p.asIdeal]

end Nyll.NeukirchUchida.Splitting
