/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Finite Euler products for the Dedekind zeta function

Remove one prime at a time by summing over its multiples. Tannery's theorem
then leaves only the unit ideal. We only need real arguments near the pole.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Filter Ideal
open scoped Topology

namespace NumberField.IdealSeries

variable {K : Type*} [Field K] [NumberField K]

/-- The contribution of an integral ideal on the real axis. The zero ideal
contributes zero when `s > 1`. -/
def weight (s : ℝ) (I : Ideal (𝓞 K)) : ℝ := ((absNorm I : ℝ) ^ s)⁻¹

theorem weight_nonneg (s : ℝ) (I : Ideal (𝓞 K)) : 0 ≤ weight s I := by
  unfold weight
  positivity

theorem weight_mul (s : ℝ) (I J : Ideal (𝓞 K)) :
    weight s (I * J) = weight s I * weight s J := by
  simp only [weight, map_mul, Nat.cast_mul, Nat.cast_nonneg, Real.mul_rpow, mul_inv_rev, mul_comm]

theorem tendsto_residue (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K s).re) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
  simpa [Function.comp_def, Complex.mul_re] using
    (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)

theorem eventually_hasSum (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ s : ℝ in 𝓝[>] 1, HasSum (weight (K := K) s) (dedekindZeta K s).re := by
  filter_upwards [(tendsto_residue K).eventually (lt_mem_nhds (dedekindZeta_residue_pos K)),
    self_mem_nhdsWithin] with s h hs
  have hs' : 1 < s := hs
  let c (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  have hz : Summable (LSeries.term c s) := by
    by_contra hn
    have hz : dedekindZeta K s = 0 := tsum_eq_zero_of_not_summable hn
    simp only [hz, Complex.zero_re, mul_zero, lt_self_iff_false] at h
  let f := weight (K := K) s
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  have ht (n : ℕ) : (∑' I : {I : Ideal (𝓞 K) // absNorm I = n}, f I) =
      Complex.reCLM (LSeries.term c s n) := by
    have hI (I : {I : Ideal (𝓞 K) // absNorm I = n}) : f I = ((n : ℝ) ^ s)⁻¹ := by
      simp only [f, weight, I.property]
    simp_rw [hI, tsum_const, nsmul_eq_mul]
    by_cases hn : n = 0
    · simp only [hn, absNorm_eq_zero_iff, Nat.card_eq_fintype_card, Fintype.card_unique,
      Nat.cast_one, CharP.cast_eq_zero, Real.zero_rpow (by linarith : s ≠ 0), inv_zero,
      mul_zero, LSeries.term_zero, Complex.reCLM_apply, Complex.zero_re]
    rw [LSeries.term_of_ne_zero hn]
    have hp := Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n) s
    rw [Complex.ofReal_natCast] at hp
    rw [← hp, show c n = ((Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) : ℂ) from
      (Complex.ofReal_natCast _).symm, ← Complex.ofReal_div]
    rw [Complex.reCLM_apply, Complex.ofReal_re, div_eq_mul_inv]
  have hv : HasSum (fun n ↦ ∑' I : {I : Ideal (𝓞 K) // absNorm I = n}, f I)
      (dedekindZeta K s).re := by
    simp_rw [ht]
    exact Complex.reCLM.hasSum hz.hasSum
  have hsum : Summable (f ∘ e) := by
    refine (summable_sigma_of_nonneg fun _ ↦ weight_nonneg _ _).mpr ⟨fun n ↦ ?_, hv.summable⟩
    have : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype
    let _ := Fintype.ofFinite {I : Ideal (𝓞 K) // absNorm I = n}
    exact (hasSum_fintype _).summable
  apply (e.hasSum_iff (f := f)).mp
  exact hsum.tsum_sigma.trans hv.tsum_eq ▸ hsum.hasSum

open Classical in
private def sift (s : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (𝓞 K)) : ℝ :=
  if ∀ p ∈ S, ¬ p.asIdeal ∣ I then weight s I else 0

private theorem sift_mul (s : ℝ) {S : Finset (HeightOneSpectrum (𝓞 K))}
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∉ S) (I : Ideal (𝓞 K)) :
    sift s S (p.asIdeal * I) = weight s p.asIdeal * sift s S I := by
  have hd (q : HeightOneSpectrum (𝓞 K)) (hq : q ∈ S) :
      q.asIdeal ∣ p.asIdeal * I ↔ q.asIdeal ∣ I := by
    rw [q.prime.dvd_mul, or_iff_right]
    intro h
    have he : p = q := HeightOneSpectrum.ext <| le_antisymm
      (Ideal.dvd_iff_le.mp h) (Ideal.dvd_iff_le.mp
        ((q.prime.dvd_prime_iff_associated p.prime).mp h).symm.dvd)
    exact hp (he ▸ hq)
  have he : (∀ q ∈ S, ¬ q.asIdeal ∣ p.asIdeal * I) ↔ ∀ q ∈ S, ¬ q.asIdeal ∣ I :=
    forall_congr' fun q ↦ forall_congr' fun hq ↦ not_congr (hd q hq)
  unfold sift
  split
  · rename_i h
    rw [ite_eq_left (he.mp h), weight_mul]
  · rename_i h
    rw [ite_eq_right (mt he.mpr h), mul_zero]

private theorem hasSum_sift {s z : ℝ} (hz : HasSum (weight (K := K) s) z)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    HasSum (sift s S) ((∏ p ∈ S, (1 - weight s p.asIdeal)) * z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [show sift (K := K) s ∅ = weight s by ext; simp only [sift,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]] using hz
  | @insert p S hp ih =>
    let f (I : Ideal (𝓞 K)) := if p.asIdeal ∣ I then sift s S I else 0
    have hf : HasSum f (weight s p.asIdeal * ((∏ q ∈ S, (1 - weight s q.asIdeal)) * z)) := by
      apply (Function.Injective.hasSum_iff (g := (p.asIdeal * ·))
        (mul_right_injective₀ p.prime.ne_zero) ?_).mp
      · simpa [Function.comp_def, f, sift_mul s hp] using ih.mul_left (weight s p.asIdeal)
      · exact fun I h ↦ ite_eq_right fun ⟨J, hJ⟩ ↦ h ⟨J, hJ.symm⟩
    have he : sift s (insert p S) = fun I ↦ sift s S I - f I := by
      ext I
      by_cases h : p.asIdeal ∣ I <;> simp only [sift, Finset.mem_insert, forall_eq_or_imp, h,
        not_true_eq_false, false_and, ↓reduceIte, sub_self, f, not_false_eq_true, true_and,
        sub_zero]
    rw [he, Finset.prod_insert hp, mul_assoc, sub_mul, one_mul]
    exact ih.sub hf

private theorem sift_top (s : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sift s S ⊤ = 1 := by
  have hn (p : HeightOneSpectrum (𝓞 K)) : ¬ p.asIdeal ∣ ⊤ :=
    fun h ↦ p.isPrime.ne_top (top_unique (Ideal.dvd_iff_le.mp h))
  simp only [sift, hn, not_false_eq_true, implies_true, ↓reduceIte, weight, absNorm_top,
    Nat.cast_one, Real.one_rpow, inv_one]

theorem prod_mul_ge_one {s z : ℝ} (hz : HasSum (weight (K := K) s) z)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    1 ≤ (∏ p ∈ S, (1 - weight s p.asIdeal)) * z := by
  rw [← (hasSum_sift hz S).tsum_eq, ← sift_top s S]
  exact (hasSum_sift hz S).summable.le_tsum _ fun I ↦ by
    unfold sift
    split <;> simp only [ne_eq, weight_nonneg, implies_true, Std.le_refl]

theorem tendsto_prod_mul {s z : ℝ} (hs : 1 < s) (hz : HasSum (weight (K := K) s) z) :
    Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦
      (∏ p ∈ S, (1 - weight s p.asIdeal)) * z) atTop (𝓝 1) := by
  classical
  let f (I : Ideal (𝓞 K)) : ℝ := if I = ⊤ then 1 else 0
  have hc (I : Ideal (𝓞 K)) : Tendsto (fun S ↦ sift s S I) atTop (𝓝 (f I)) := by
    apply tendsto_const_nhds.congr'
    by_cases htop : I = ⊤
    · simp only [htop, ↓reduceIte, sift_top, EventuallyEq.refl, f]
    by_cases hb : I = ⊥
    · simp only [hb, bot_ne_top, ↓reduceIte, sift, dvd_bot, not_true_eq_false, imp_false,
      weight, absNorm_bot, CharP.cast_eq_zero, Real.zero_rpow (by linarith : s ≠ 0), inv_zero,
      ite_self, EventuallyEq.refl, f]
    obtain ⟨M, hM, hle⟩ := I.exists_le_maximal htop
    let p : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, ne_bot_of_le_ne_bot hb hle⟩
    filter_upwards [eventually_ge_atTop {p}] with S hS
    have hd : ¬ (∀ q ∈ S, ¬ q.asIdeal ∣ I) := fun h ↦
      h p (Finset.singleton_subset_iff.mp hS) (Ideal.dvd_iff_le.mpr hle)
    simp only [htop, ↓reduceIte, sift, hd, f]
  have hl := tendsto_tsum_of_dominated_convergence (f := sift s) hz.summable hc
    (Eventually.of_forall fun S I ↦ by
      unfold sift
      split <;> simp only [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg s I), Std.le_refl,
        norm_zero, weight_nonneg])
  have hf : ∑' I, f I = 1 := by
    rw [tsum_eq_single ⊤ (fun I h ↦ by simp only [h, ↓reduceIte, f])]
    simp only [↓reduceIte, f]
  simpa only [(hasSum_sift hz _).tsum_eq, hf] using hl

end NumberField.IdealSeries
