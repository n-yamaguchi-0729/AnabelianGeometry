/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.PrimeTransport
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# A congruence test for fixed radicals

Let ζ have prime order p. Factor zᵖ − 1 and divide each factor by ζ − 1.
After clearing denominators the new factors have pairwise unit differences
at the selected prime. This works even above p, where all p-th roots of
unity have the same reduction.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open Polynomial NumberField Finset
open scoped Pointwise

variable {A : Type*} [Field A] {p : ℕ}

private lemma integral_of_prod_sub (u : ℕ → 𝓞 A) (hp : 0 < p) (c : 𝓞 A) (x : A)
    (h : ∏ i ∈ range p, (x - u i) = (c : A)) : IsIntegral ℤ x := by
  apply isIntegral_trans (A := 𝓞 A) x
  refine ⟨(∏ i ∈ range p, (X - C (u i))) - C c, ?_, ?_⟩
  · apply (monic_prod_X_sub_C u (range p)).sub_of_left
    refine degree_C_le.trans_lt ?_
    rw [degree_eq_natDegree (monic_prod_X_sub_C _ _).ne_zero,
      natDegree_prod _ _ (fun i _ ↦ X_sub_C_ne_zero _)]
    simpa using hp
  change aeval x ((∏ i ∈ range p, (X - C (u i))) - C c) = 0
  simp only [map_sub, map_prod, aeval_X, aeval_C]
  exact sub_eq_zero.mpr h

private lemma scaled_factors (hp : p.Prime) {ζ : 𝓞 A} (hζ : IsPrimitiveRoot ζ p)
    (d c : 𝓞 A) (z : A) (hz : (d : A) ^ p * (z ^ p - 1) = ((ζ : A) - 1) ^ p * c) :
    ∃ y : ℕ → 𝓞 A, (∏ i ∈ range p, y i) = c ∧
      ∀ i, (y i : A) * ((ζ : A) - 1) = d * (z - (ζ : A) ^ i) := by
  have hζ' : IsPrimitiveRoot (ζ : A) p := hζ.map_of_injective
    (show Function.Injective (algebraMap (𝓞 A) A) from fun _ _ ↦ RingOfIntegers.ext)
  have hn : (ζ : A) - 1 ≠ 0 := hζ'.sub_one_ne_zero hp.one_lt
  let u (i : ℕ) : 𝓞 A := d * ∑ j ∈ range i, ζ ^ j
  let x : A := d * (z - 1) / ((ζ : A) - 1)
  have hx (i : ℕ) : (x - u i) * ((ζ : A) - 1) = d * (z - (ζ : A) ^ i) := by
    have hu : (u i : A) * ((ζ : A) - 1) = d * ((ζ : A) ^ i - 1) := by
      simpa only [u, map_mul, map_pow, map_sub, map_one, mul_assoc,
        RingOfIntegers.coe_eq_algebraMap] using
        congrArg (algebraMap (𝓞 A) A) (congrArg (d * ·) (geom_sum_mul ζ i))
    rw [sub_mul, hu, div_mul_cancel₀ _ hn]
    ring
  have hprod : ∏ i ∈ range p, (x - u i) = (c : A) := by
    have he : z ^ p - 1 = ∏ i ∈ range p, (z - (ζ : A) ^ i) := by
      simpa only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one] using
        congrArg (eval z) (X_pow_sub_C_eq_prod hζ' hp.pos (one_pow p))
    apply mul_right_cancel₀ (pow_ne_zero p hn)
    have eq : ((ζ : A) - 1) ^ p = ∏ _i ∈ range p, ((ζ : A) - 1) := by simp only [prod_const,
      card_range]
    rw [eq, ← prod_mul_distrib]
    simp only [hx, prod_mul_distrib, prod_const, card_range, ← he, hz, mul_comm (c : A)]
  let t : 𝓞 A := ⟨x, integral_of_prod_sub u hp.pos c x hprod⟩
  refine ⟨fun i ↦ t - u i, RingOfIntegers.ext ?_, hx⟩
  rw [RingOfIntegers.coe_eq_algebraMap, map_prod]
  exact hprod

variable {K : Type*} [Field K] [Algebra K A] {σ : Gal(A/K)}
    {P : Ideal (𝓞 A)} [P.IsPrime]

/-- If the scaled p-th power difference vanishes at a stable prime,
then the p-th root is fixed. No condition on the residue characteristic
is needed. -/
theorem fixed_of_radical_congruence (hp : p.Prime) {ζ : 𝓞 A} (hζ : IsPrimitiveRoot ζ p)
    (hP : σ ∈ MulAction.stabilizer Gal(A/K) P) (hσζ : σ ζ = ζ)
    {d c : 𝓞 A} (hd : d ∉ P) (hσd : σ d = d) (hc : c ∈ P)
    (z : A) (hz : (d : A) ^ p * (z ^ p - 1) = ((ζ : A) - 1) ^ p * c)
    (hσz : σ (z ^ p) = z ^ p) : σ z = z := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ' : IsPrimitiveRoot (ζ : A) p := hζ.map_of_injective
    (show Function.Injective (algebraMap (𝓞 A) A) from fun _ _ ↦ RingOfIntegers.ext)
  by_contra hn
  have hz₀ : z ≠ 0 := by rintro rfl; exact hn (map_zero _)
  have hu : (σ z / z) ^ p = 1 := by
    rw [div_pow, ← map_pow, hσz, div_self (pow_ne_zero p hz₀)]
  obtain ⟨k, _, hk⟩ := hζ'.eq_pow_of_pow_eq_one hu
  have hcop : k.Coprime p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro he
    exact hn ((div_eq_one_iff_eq hz₀).mp (hk.symm.trans ((hζ'.pow_eq_one_iff_dvd k).mpr he)))
  obtain ⟨y, hy, hy'⟩ := scaled_factors hp hζ d c z hz
  have hprod : ∏ i ∈ range p, Ideal.Quotient.mk P (y i) = 0 := by
    rw [← map_prod, hy, Ideal.Quotient.eq_zero_iff_mem.mpr hc]
  obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp hprod
  have hi' := Ideal.Quotient.eq_zero_iff_mem.mp hi
  have hs : σ • y i ∈ P := by
    simpa only [MulAction.mem_stabilizer_iff.mp hP] using
      (Ideal.smul_mem_pointwise_smul_iff (a := σ)).mpr hi'
  let u := ∑ j ∈ range k, ζ ^ j
  have he : σ • y i - ζ ^ k * y i = d * (ζ ^ i * u) := by
    apply RingOfIntegers.ext
    change σ (y i) - (ζ : A) ^ k * y i = (d : A) * ((ζ : A) ^ i * u)
    have hu' : (u : A) * ((ζ : A) - 1) = (ζ : A) ^ k - 1 := by
      simpa only [map_mul, map_pow, map_sub, map_one, RingOfIntegers.coe_eq_algebraMap] using
        congrArg (algebraMap (𝓞 A) A) (geom_sum_mul ζ k)
    have he' := congrArg σ (hy' i)
    rw [map_mul, map_mul, map_sub, map_sub, map_pow, map_one, hσζ, hσd,
      ← (eq_div_iff hz₀).mp hk] at he'
    apply mul_right_cancel₀ (hζ'.sub_one_ne_zero hp.one_lt)
    rw [sub_mul, he', mul_assoc, hy', mul_assoc (d : A), mul_assoc _ (u : A), hu']
    ring
  have hmem := P.sub_mem hs (P.mul_mem_left (ζ ^ k) hi')
  rw [he] at hmem
  exact P.notMem_of_isUnit (((hζ.isUnit hp.ne_zero).pow i).mul
    (hζ.geom_sum_isUnit hp.two_le hcop))
    ((Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left hd)

end Nyll.NeukirchUchida.ArithmeticPlaces
