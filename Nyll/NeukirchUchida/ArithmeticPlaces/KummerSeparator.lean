/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.KummerApproximation
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-!
# Separation by fixed integral elements

Multiply the finite orbit of an integral element separating two primes.
The powers of this product eventually repeat modulo a given nonzero
modulus, as one sees by passing to a finite number field.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField Finset
open scoped Pointwise

variable {A : Type*} [Field A] [CharZero A] [IsAlgClosure ℚ A]

private lemma power_repetition (u c : 𝓞 A) (hc : c ≠ 0) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ c ∣ u ^ k * (1 - u ^ m) := by
  let E := FiniteGaloisIntermediateField.adjoin ℚ {(u : A), (c : A)}
  have : NumberField E := { to_finiteDimensional := inferInstance }
  have hE (x : 𝓞 A) (hx : (x : A) ∈ ({(u : A), (c : A)} : Set A)) :
      ∃ y : 𝓞 E, algebraMap (𝓞 E) (𝓞 A) y = x := by
    let z : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ _ hx⟩
    have hz : IsIntegral ℤ z := IsIntegral.tower_bot (algebraMap E A).injective x.property
    exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨u', hu'⟩ := hE u (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
    algebraMap.coe_inj, true_or])
  obtain ⟨c', hc'⟩ := hE c (by simp only [Set.mem_insert_iff, algebraMap.coe_inj,
    Set.mem_singleton_iff, or_true])
  have hn : c' ≠ 0 := by rintro rfl; exact hc (hc'.symm.trans (map_zero _))
  let I : Ideal (𝓞 E) := Ideal.span {c'}
  have : Finite (𝓞 E ⧸ I) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.not.mpr hn)
  let f (k : ℕ) := Ideal.Quotient.mk I (u' ^ (k + 1))
  have he : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact hij.lt_or_gt.elim (fun h ↦ ⟨i, j, h, he⟩) (fun h ↦ ⟨j, i, h, he.symm⟩)
  obtain ⟨i, j, hij, he⟩ := he
  have hd : c' ∣ u' ^ (i + 1) * (1 - u' ^ (j - i)) := by
    rw [mul_sub, mul_one, ← pow_add, show i + 1 + (j - i) = j + 1 by omega]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  refine ⟨i + 1, j - i, by omega, by omega, ?_⟩
  simpa only [map_mul, map_pow, map_sub, map_one, hu', hc'] using
    map_dvd (algebraMap (𝓞 E) (𝓞 A)) hd

private lemma finite_period (σ : Gal(A/ℚ)) (u : 𝓞 A) :
    ∃ n : ℕ, 0 < n ∧ σ ^ n • u = u := by
  let E := FiniteGaloisIntermediateField.adjoin ℚ {(u : A)}
  let x : E := ⟨u, FiniteGaloisIntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  let ρ : Gal(A/ℚ) →* Gal(E/ℚ) := AlgEquiv.restrictNormalHom E
  refine ⟨orderOf (ρ σ), orderOf_pos _, RingOfIntegers.ext ?_⟩
  have h := pow_orderOf_eq_one (ρ σ)
  rw [← map_pow] at h
  exact (AlgEquiv.restrictNormal_commutes (σ ^ orderOf (ρ σ)) E x).symm.trans
    (congrArg (algebraMap E A) (DFunLike.congr_fun h x))

variable {σ : Gal(A/ℚ)} {P Q : Ideal (𝓞 A)} [P.IsPrime] [Q.IsPrime]

private theorem invariant_separator (hp : P ≠ ⊥) (hq : Q ≠ ⊥) (hne : P ≠ Q)
    (hQ : σ ∈ MulAction.stabilizer Gal(A/ℚ) Q) :
    ∃ v : 𝓞 A, σ • v = v ∧ v ∈ P ∧ Ideal.Quotient.mk Q v = 1 := by
  have : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under P
    ((Ideal.IsPrime.under ℤ P).isMaximal (Ideal.under_ne_bot ℤ hp))
  have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q
    ((Ideal.IsPrime.under ℤ Q).isMaximal (Ideal.under_ne_bot ℤ hq))
  obtain ⟨u, hu, y, hy, he⟩ := Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_of_isMaximal hne)
  obtain ⟨n, hn, h⟩ := finite_period σ u
  refine ⟨∏ i ∈ range n, σ ^ i • u, ?_, ?_, ?_⟩
  · change MulSemiringAction.toRingHom _ (𝓞 A) σ (∏ i ∈ range n, σ ^ i • u) = _
    rw [map_prod]
    have heq := (prod_range_succ' (fun i ↦ σ ^ i • u) n).symm.trans
      (prod_range_succ (fun i ↦ σ ^ i • u) n)
    simp only [pow_succ', mul_smul, pow_zero, one_smul, h] at heq
    exact mul_right_cancel₀ (show u ≠ 0 from by
      rintro rfl
      exact Q.notMem_of_isUnit isUnit_one (by simpa [← he] using hy)) heq
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_prod]
    exact prod_eq_zero_iff.mpr ⟨0, mem_range.mpr hn, by
      simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hu)⟩
  rw [map_prod]
  apply prod_eq_one
  intro i _
  have hi : σ ^ i • y ∈ Q := by
    simpa only [MulAction.mem_stabilizer_iff.mp (pow_mem hQ i)] using
      (Ideal.smul_mem_pointwise_smul_iff (a := σ ^ i)).mpr hy
  have he' := congrArg (MulSemiringAction.toRingHom _ (𝓞 A) (σ ^ i)) he
  rw [map_add, map_one] at he'
  change σ ^ i • u + σ ^ i • y = 1 at he'
  have heq := congrArg (Ideal.Quotient.mk Q) he'
  rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hi, add_zero, map_one] at heq

/-- Invariant elements vanishing at opposite primes and whose product is
divisible by a prescribed nonzero integral element. -/
theorem invariant_factors (hp : P ≠ ⊥) (hq : Q ≠ ⊥) (hne : P ≠ Q)
    (hQ : σ ∈ MulAction.stabilizer Gal(A/ℚ) Q) (c : 𝓞 A) (hc : c ≠ 0) :
    ∃ a b : 𝓞 A, σ • a = a ∧ σ • b = b ∧ a ∈ P ∧ b ∉ P ∧ b ∈ Q ∧ a ∉ Q ∧ c ∣ a * b := by
  obtain ⟨u, hu, hp', hq'⟩ := invariant_separator hp hq hne hQ
  obtain ⟨k, m, hk, hm, hd⟩ := power_repetition u c hc
  refine ⟨u ^ k, 1 - u ^ m, by rw [smul_pow', hu], ?_,
    P.pow_mem_of_mem hp' k hk, ?_, ?_, ?_, hd⟩
  · change MulSemiringAction.toRingHom _ (𝓞 A) σ (1 - u ^ m) = _
    rw [map_sub, map_one, map_pow]
    exact congrArg (fun z => 1 - z ^ m) hu
  · intro hb
    exact P.notMem_of_isUnit isUnit_one ((P.sub_mem_iff_left (P.pow_mem_of_mem hp' m hm)).mp hb)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow, hq', one_pow, sub_self]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, hq', one_pow]
  exact one_ne_zero

end Nyll.NeukirchUchida.ArithmeticPlaces
