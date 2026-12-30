/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Steinberg
public import Nyll.NeukirchUchida.Rigid.Primary
public import Nyll.NeukirchUchida.Positive.Tame.Units
public import Nyll.NeukirchUchida.Positive.KummerDescent

/-! # Rigidity of Kummer characters under primary extraction -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic Rigid

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {f g : K → ZMod ℓ} {ζ : A}

private theorem equal_of_quotient (hf : IsLog f) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    f x = f y ↔ f (x / y) = 0 := by
  rw [div_eq_mul_inv, hf.mul hx (inv_ne_zero hy), hf.inv, ← sub_eq_add_neg, sub_eq_zero]

private theorem rigid_of_kernel (hf : IsLog f) (hg : IsLog g)
    (h : ∀ x, f x = 0 ↔ g x = 0) (hr : RigidSum g) : RigidSum f := by
  have he {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : f x = f y ↔ g x = g y :=
    (equal_of_quotient hf hx hy).trans ((h _).trans (equal_of_quotient hg hx hy).symm)
  intro x y hx hy hxy
  have hn : x + y ≠ 0 := fun e ↦ hxy (by rw [eq_neg_of_add_eq_zero_left e, hf.neg])
  exact (hr hx hy (mt (he hx hy).mpr hxy)).imp (he hn hx).mpr (he hn hy).mpr

variable {s t : Gal(A/K)} [IsAlgClosure K A]

private theorem primary_kernel
    (hs : s ∈ closure {u | ∃ n : ℕ, ¬ ℓ ∣ n ∧ t ^ n = u})
    (hf : Cyclotomic.Exponents (algebraMap K A) ζ t f)
    (hg : Cyclotomic.Exponents (algebraMap K A) ζ s g) (x : K) :
    f x = 0 ↔ g x = 0 := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A x) hℓ.out.pos
  let O := {u : Gal(A/K) | s⁻¹ * u ∈ MulAction.stabilizer Gal(A/K) y}
  have hO : IsOpen O := (stabilizer_isOpen_of_isIntegral (K := K) y).preimage
    (continuous_const.mul continuous_id)
  have h₁ : s ∈ O := by
    change s⁻¹ * s ∈ MulAction.stabilizer Gal(A/K) y
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  obtain ⟨_, he, n, hn, rfl⟩ := (mem_closure_iff.mp hs) O hO h₁
  change s.symm ((t ^ n) y) = y at he
  have hn' : (n : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  rw [hf.power hg hy (s.symm_apply_eq.mp he).symm, mul_eq_zero, or_iff_left hn']

variable {p : ℕ} [Fact p.Prime] [CharP A p] [CompactSpace Gal(A/K)]

private theorem rigid_expanding (ho : Odd ℓ) (hne : ℓ ≠ p)
    {q : ℕ} (h : PowerPair ℓ s t q) (hf : Cyclotomic.Exponents (algebraMap K A) ζ t f) :
    RigidSum f := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := neZero_cast A ((Nat.coprime_primes (Fact.out : p.Prime) hℓ.out).mpr hne.symm)
  obtain ⟨U, hu⟩ := h.unit_valuation ho hne
  let v := U.valuation.comap (algebraMap K A)
  have he {x y : K} (hy : y ≠ 0) (hv : v x = v y) : f x = f y := by
    have hx : x ≠ 0 := v.ne_zero_iff.mp (hv.trans_ne (v.ne_zero_iff.mpr hy))
    apply (equal_of_quotient (hf.log ho) hx hy).mpr
    obtain ⟨u, h₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A (x / y)) hℓ.out.pos
    refine (hf.zero_iff h₀).mpr (hu u ?_ (by rw [h₀, t.commutes]))
    apply (pow_eq_one_iff_of_nonneg zero_le hℓ.out.ne_zero).mp
    rw [← map_pow, h₀]
    change v (x / y) = 1
    rw [map_div₀, hv, div_self (v.ne_zero_iff.mpr hy)]
  intro x y hx hy hxy
  rcases lt_or_gt_of_ne (mt (he hy) hxy) with hlt | hgt
  · exact Or.inr (he hy (v.map_add_eq_of_lt_right hlt))
  exact Or.inl (he hx (v.map_add_eq_of_lt_left hgt))

/-- If each nontrivial primary element of a closed subgroup has an
expanding conjugator, all its mod-ℓ Kummer characters are rigid. -/
theorem rigid_of_primary_pairs (ho : Odd ℓ) (hne : ℓ ≠ p)
    (H : Subgroup Gal(A/K)) (hc : IsClosed (H : Set Gal(A/K)))
    (hp : ∀ s ∈ H, IsPElement ℓ s → s ≠ 1 → ∃ σ q, PowerPair ℓ σ s q)
    (ht : t ∈ H) (hf : Cyclotomic.Exponents (algebraMap K A) ζ t f) : RigidSum f := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨s, hs, he⟩ := Rigid.exists_primary hℓ.out t
  have hm : s ∈ H := by
    refine closure_minimal ?_ hc he
    rintro _ ⟨n, _, rfl⟩
    exact H.pow_mem ht n
  obtain ⟨g, hg⟩ := exists_exponents (algebraMap K A) hf.prim
    (hs.fixes_prime hℓ.out) s.commutes
  apply rigid_of_kernel (hf.log ho) (hg.log ho) (primary_kernel he hf hg)
  by_cases h : s = 1
  · have hz (x : K) : g x = 0 := by
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A x) hℓ.out.pos
      exact (hg.zero_iff hu).mpr (by rw [h]; rfl)
    exact fun _ _ _ _ hxy ↦ False.elim (hxy ((hz _).trans (hz _).symm))
  obtain ⟨σ, q, hq⟩ := hp _ hm hs h
  exact rigid_expanding ho hne hq hg

end Nyll.NeukirchUchida.Positive
