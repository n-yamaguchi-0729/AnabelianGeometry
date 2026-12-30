/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.Tame
import Mathlib.RingTheory.Filtration

/-!
# Approximating a decomposition-fixed integer by invariants

The Chinese remainder theorem supplies a factor supported at a single
prime modulo a prescribed power. Its product over the stabilizer is an
invariant cutoff. Summation over the resulting orbit avoids division by
the order of the stabilizer.
-/

public section

open Ideal MulAction
open scoped Pointwise

namespace Nyll.NeukirchUchida.LocalShape

variable {R S G : Type*} [CommRing R] [CommRing S] [Group G] [Finite G]
    [MulSemiringAction G R] {P : Ideal R}

private theorem exists_cutoff [P.IsMaximal] (G : Type*) [Group G] [Finite G]
    [MulSemiringAction G R] (k : ℕ) :
    ∃ e : R, Ideal.Quotient.mk (P ^ k) e = 1 ∧
      (∀ g ∈ stabilizer G P, g • e = e) ∧
      ∀ g ∉ stabilizer G P, Ideal.Quotient.mk (P ^ k) (g • e) = 0 := by
  classical
  let := Fintype.ofFinite G
  let D := stabilizer G P
  let := Fintype.ofFinite D
  let s := Finset.univ.filter (fun g : G ↦ g ∉ D)
  have hcop (g : G) (hg : g ∈ s) : IsCoprime (P ^ k) ((g • P) ^ k) := by
    have : (g • P).IsMaximal := by
      change (P.map (MulSemiringAction.toRingEquiv G R g : R →+* R)).IsMaximal
      infer_instance
    exact (Ideal.isCoprime_of_isMaximal
      (fun he ↦ (Finset.mem_filter.mp hg).2 (mem_stabilizer_iff.mpr he.symm))).pow
  obtain ⟨a, ha, e, he, heq⟩ := (Ideal.isCoprime_biInf hcop).exists
  refine ⟨∏ d : D, d • e, ?_, fun g hg ↦ Finset.smul_prod_perm e (⟨g, hg⟩ : D), ?_⟩
  · rw [map_prod]
    apply Finset.prod_eq_one
    intro d _
    have h : d • a ∈ P ^ k := smul_mem_pow d.property ha
    rw [eq_sub_of_add_eq' heq, smul_sub, smul_one, map_sub, map_one,
      Ideal.Quotient.eq_zero_iff_mem.mpr h, sub_zero]
  · intro g hg
    simp only [Submodule.mem_iInf] at he
    have h : e ∈ (g⁻¹ • P) ^ k := he g⁻¹ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h ↦ hg (D.inv_mem_iff.mp h)⟩)
    rw [← smul_pow', Ideal.mem_inv_pointwise_smul_iff] at h
    rw [Finset.smul_prod', map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : D))
      (by rw [one_smul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h)

/-- A stabilizer-fixed element can be approximated to every finite order by
elements fixed under the entire group. -/
theorem approx_invariant [P.IsMaximal] (k : ℕ) {x : R}
    (hx : ∀ g ∈ stabilizer G P, g • x = x) :
    ∃ y : R, (∀ g : G, g • y = y) ∧ x - y ∈ P ^ k := by
  classical
  obtain ⟨e, he, he', he''⟩ := exists_cutoff (P := P) G k
  let z := x * e
  have : Finite (orbit G z) := Set.finite_range (fun g : G ↦ g • z)
  let := Fintype.ofFinite (orbit G z)
  refine ⟨∑ t : orbit G z, t.val, fun g ↦ ?_, ?_⟩
  · rw [Finset.smul_sum]
    exact Equiv.sum_comp (MulAction.toPerm g) (fun t : orbit G z ↦ t.val)
  · rw [← Ideal.Quotient.eq, map_sum,
      Fintype.sum_eq_single (⟨z, mem_orbit_self _⟩ : orbit G z)]
    · change _ = Ideal.Quotient.mk (P ^ k) (x * e)
      rw [map_mul, he, mul_one]
    · rintro ⟨_, g, rfl⟩ hn
      have hg : g ∉ stabilizer G P := fun h ↦ hn (Subtype.ext (by
        change g • (x * e) = x * e
        rw [smul_mul', hx g h, he' g h]))
      change Ideal.Quotient.mk (P ^ k) (g • (x * e)) = 0
      rw [smul_mul', map_mul, he'' g hg, mul_zero]

/-- Powers at a prime of a Dedekind domain contract into arbitrarily high
powers of its restriction. -/
theorem exists_comap_power [IsDedekindDomain R] [IsDedekindDomain S]
    {f : R →+* S} (hf : Function.Injective f) {Q : Ideal S} [Q.IsPrime]
    (hP : Q.comap f ≠ ⊥) (n : ℕ) : ∃ k : ℕ, (Q ^ k).comap f ≤ Q.comap f ^ n := by
  have hex : ∃ k : ℕ, ¬Q.comap f ^ n ≤ (Q ^ k).comap f := by
    by_contra! h
    have hle : Q.comap f ^ n ≤ (⨅ k : ℕ, Q ^ k).comap f := by
      rw [Ideal.comap_iInf]
      exact le_iInf h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain Q Ideal.IsPrime.ne_top',
      Ideal.comap_bot_of_injective f hf] at hle
    exact (pow_ne_zero n hP) (bot_unique hle)
  obtain ⟨k, hk⟩ := hex
  have hd : (Q ^ k).comap f ∣ Q.comap f ^ k := by
    rw [Ideal.dvd_iff_le, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono Ideal.map_comap_le _
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime hP inferInstance) k).mp hd
  rw [associated_eq_eq] at hi
  rw [hi] at hk
  refine ⟨k, ?_⟩
  rw [hi]
  exact Ideal.pow_le_pow_right (lt_of_not_ge (mt Ideal.pow_le_pow_right hk)).le

end Nyll.NeukirchUchida.LocalShape
