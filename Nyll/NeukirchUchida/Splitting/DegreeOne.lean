/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Splitting.Higher

/-!
# A degree-one prime test for extensions of number fields

If almost every prime ideal of prime norm had two distinct lifts of the
same norm, the zeta function upstairs would dominate the square of the
one downstairs up to a constant. Both have simple poles at one.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Filter Ideal
open scoped Topology

namespace Nyll.NeukirchUchida.Splitting

variable {K : Type*} [Field K] [NumberField K]

variable (L : Type*) [Field L] [NumberField L] [Algebra K L]

/-- A prime ideal admits two distinct lifts without residue field growth. -/
def TwoAbove (p : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ e : Bool ↪ HeightOneSpectrum (𝓞 L), ∀ i,
    (e i).under (𝓞 K) = p ∧ absNorm (e i).asIdeal = absNorm p.asIdeal

private theorem sq_prod_mul_ge_one {s z : ℝ} (hz : HasSum (weight (K := L) s) z)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (hS : ∀ p ∈ S, TwoAbove L p) :
    1 ≤ (∏ p ∈ S, (1 - weight s p.asIdeal)) ^ 2 * z := by
  classical
  choose e he using fun p : S ↦ hS p p.property
  let f (x : S × Bool) := e x.1 x.2
  have hf : Function.Injective f := by
    rintro ⟨p, i⟩ ⟨q, j⟩ (h : e p i = e q j)
    have heq : p = q := Subtype.ext ((he p i).1.symm.trans
      ((congrArg (HeightOneSpectrum.under (𝓞 K)) h).trans (he q j).1))
    subst q
    rw [(e p).injective h]
  have h := prod_mul_ge_one hz (Finset.univ.image f)
  rw [Finset.prod_image hf.injOn, Fintype.prod_prod_type] at h
  have hw (p : S) (i : Bool) : weight s (f (p, i)).asIdeal = weight s p.val.asIdeal := by
    simp only [weight, f, (he p i).2]
  rw [← Finset.prod_attach S (fun p ↦ 1 - weight s p.asIdeal)]
  simpa only [hw, Finset.prod_const, Finset.card_univ, Fintype.card_bool, Finset.prod_pow,
    Finset.univ_eq_attach] using h

private theorem sq_le {s c x y : ℝ} (hs : 1 < s)
    (hx : HasSum (weight (K := K) s) x) (hy : HasSum (weight (K := L) s) y)
    (h : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ p ∈ S, ¬ TwoAbove L p) → c ≤ ∏ p ∈ S, (1 - weight s p.asIdeal))
    (hc : 0 < c) : c ^ 2 * x ^ 2 ≤ y := by
  classical
  have ht := ((tendsto_prod_mul hs hx).pow 2).mul_const y
  rw [one_pow, one_mul] at ht
  refine ge_of_tendsto ht <| Eventually.of_forall fun S ↦ ?_
  let g := S.filter (TwoAbove L)
  let b := S.filter fun p ↦ ¬ TwoAbove L p
  have hg := sq_prod_mul_ge_one L hy g (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  have hb := h b (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  rw [← Finset.prod_filter_mul_prod_filter_not S (TwoAbove L), mul_pow, mul_pow]
  calc
    _ ≤ (∏ p ∈ b, (1 - weight s p.asIdeal)) ^ 2 * x ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hb 2) (sq_nonneg _)
    _ ≤ _ := by
      convert le_mul_of_one_le_right (by positivity :
        0 ≤ (∏ p ∈ b, (1 - weight s p.asIdeal)) ^ 2 * x ^ 2) hg using 1
      dsimp only [g, b]
      ring

/-- Infinitely many primes of residue degree one over ℚ do not admit two
distinct lifts of residue degree one to `L`. No normality assumption is needed. -/
theorem infinite_degreeOne_no_twoAbove :
    Set.Infinite {p : HeightOneSpectrum (𝓞 K) |
      (absNorm p.asIdeal).Prime ∧ ¬ TwoAbove L p} := by
  intro hfin
  obtain ⟨c, hc, h⟩ := exists_prod_lower_bound hfin.toFinset
  have hK := ((tendsto_residue K).pow 2).const_mul (c ^ 2)
  have hL := ((show Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) from
    tendsto_nhdsWithin_of_tendsto_nhds <| tendsto_id).sub_const 1).mul (tendsto_residue L)
  have hle : c ^ 2 * dedekindZeta_residue K ^ 2 ≤ (1 - 1) * dedekindZeta_residue L := by
    refine le_of_tendsto_of_tendsto hK hL ?_
    filter_upwards [self_mem_nhdsWithin, eventually_hasSum K, eventually_hasSum L] with s hs hx hy
    have hxy := sq_le L (show 1 < s from hs) hx hy (fun S hS ↦ h s hs S fun p hp hn ↦
      hfin.mem_toFinset.mpr ⟨hn, hS p hp⟩) hc
    dsimp only [id]
    rw [mul_pow, mul_left_comm, ← mul_assoc (s - 1), ← sq]
    exact mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
  rw [sub_self, zero_mul] at hle
  exact (mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos (dedekindZeta_residue_pos K))).not_ge hle

end Nyll.NeukirchUchida.Splitting
