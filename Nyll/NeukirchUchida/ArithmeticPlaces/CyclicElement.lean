/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.PrimeTransport
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.Integral

/-!
# Detecting a nontrivial automorphism by a prime radical

Pass to an element of prime order on a finite Galois layer. A further
power fixes the corresponding roots of unity without changing the order
on that layer. Independence of characters then supplies a nonzero
eigenvector, which can be scaled to be integral.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField Finset

variable {A E : Type*} [Field A] [Field E] [CharZero A] [CharZero E] {p : ℕ}

private lemma exists_nonzero_sum (τ : Gal(E/ℚ)) (hp : 0 < p) (hτ : orderOf τ = p)
    (j : E →+* A) (ζ : A) :
    ∃ x : E, (∑ i ∈ range p, ζ ^ i * j ((τ ^ i) x)) ≠ 0 := by
  let f : Fin p → E →* A := fun i ↦ j.toMonoidHom.comp (τ ^ i.val).toAlgHom.toMonoidHom
  have hf : Function.Injective f := by
    intro i k hik
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (show i.val < orderOf τ by rw [hτ]; exact i.isLt)
      (show k.val < orderOf τ by rw [hτ]; exact k.isLt)
      (AlgEquiv.ext fun x ↦ j.injective (DFunLike.congr_fun hik x))
  have hi := (linearIndependent_monoidHom E A).comp f hf
  by_contra! hz
  have he : ∑ i : Fin p, ζ ^ i.val • (f i : E → A) = 0 := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h := hz x
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact h
  have := linearIndependent_iff'.mp hi univ (fun i ↦ ζ ^ i.val) he ⟨0, hp⟩ (mem_univ _)
  exact one_ne_zero ((pow_zero ζ).symm.trans this)

private lemma exists_eigenvector (σ : Gal(A/ℚ)) (τ : Gal(E/ℚ)) (hp : p.Prime)
    (hτ : orderOf τ = p) (j : E →+* A) (hj : ∀ x, j (τ x) = σ (j x))
    {ζ : A} (hζ : IsPrimitiveRoot ζ p) (hσζ : σ ζ = ζ) :
    ∃ u : A, σ u ≠ u ∧ σ (u ^ p) = u ^ p := by
  obtain ⟨x, hx⟩ := exists_nonzero_sum τ hp.pos hτ j ζ
  let f (i : ℕ) := ζ ^ i * j ((τ ^ i) x)
  let u := ∑ i ∈ range p, f i
  have he : ζ * σ u = u := by
    have heq := (sum_range_succ' f p).symm.trans (sum_range_succ f p)
    have hf : f p = f 0 := by
      have ho : τ ^ p = 1 := hτ ▸ pow_orderOf_eq_one τ
      simp only [f, hζ.pow_eq_one, ho, pow_zero]
    rw [hf] at heq
    unfold u
    rw [map_sum, mul_sum]
    refine Eq.trans (sum_congr rfl ?_) (add_right_cancel heq)
    intro i _
    unfold f
    rw [map_mul, map_pow, hσζ, pow_succ' ζ, pow_succ' τ, AlgEquiv.mul_apply, hj, mul_assoc]
  refine ⟨u, ?_, ?_⟩
  · intro h
    rw [h] at he
    exact hζ.sub_one_ne_zero hp.one_lt
      (sub_eq_zero.mpr (mul_right_cancel₀ hx (he.trans (one_mul _).symm)))
  rw [map_pow]
  simpa only [mul_pow, hζ.pow_eq_one, one_mul] using congrArg (· ^ p) he

private lemma fixes_roots (σ : Gal(A/ℚ)) (hp : p.Prime)
    {ζ : A} (hζ : IsPrimitiveRoot ζ p) : (σ ^ (p - 1)) ζ = ζ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : (IsPrimitiveRoot.autToPow ℚ hζ) (σ ^ (p - 1)) = 1 := by
    rw [map_pow, ← Nat.totient_prime hp, ← ZMod.card_units_eq_totient]
    exact pow_card_eq_one
  have h := IsPrimitiveRoot.autToPow_spec ℚ hζ (σ ^ (p - 1))
  rw [hc, ← map_one (IsPrimitiveRoot.autToPow ℚ hζ),
    IsPrimitiveRoot.autToPow_spec] at h
  exact h.symm

private lemma integral_eigenvector [IsAlgClosure ℚ A] {σ : Gal(A/ℚ)}
    (h : ∃ u : A, σ u ≠ u ∧ σ (u ^ p) = u ^ p) :
    ∃ u : 𝓞 A, σ u ≠ u ∧ σ ((u : A) ^ p) = (u : A) ^ p := by
  obtain ⟨u, hn, hu⟩ := h
  have ha : IsAlgebraic ℤ u :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr (Algebra.IsAlgebraic.isAlgebraic u)
  obtain ⟨m, hm, hmu⟩ := ha.exists_integral_multiple
  rw [zsmul_eq_mul] at hmu
  have h₀ : (m : A) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine ⟨⟨_, hmu⟩, ?_, ?_⟩
  · change σ (m * u) ≠ m * u
    rw [map_mul, map_intCast]
    exact fun he ↦ hn (mul_left_cancel₀ h₀ he)
  change σ ((m * u) ^ p) = (m * u) ^ p
  rw [mul_pow, map_mul, hu, map_pow, map_intCast]

/-- A nonidentity automorphism has a power fixing a primitive p-th root
of unity and moving some integral p-th root of a fixed element. -/
theorem exists_moved_radical [IsAlgClosure ℚ A] {σ : Gal(A/ℚ)} (hσ : σ ≠ 1) :
    ∃ (n p : ℕ) (ζ u : 𝓞 A), p.Prime ∧ IsPrimitiveRoot ζ p ∧ (σ ^ n) ζ = ζ ∧
      (σ ^ n) u ≠ u ∧ (σ ^ n) ((u : A) ^ p) = (u : A) ^ p := by
  obtain ⟨x, hx⟩ : ∃ x : A, σ x ≠ x := by
    by_contra! h
    exact hσ (AlgEquiv.ext h)
  let E := FiniteGaloisIntermediateField.adjoin ℚ {x}
  let y : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  let ρ : Gal(A/ℚ) →* Gal(E/ℚ) := AlgEquiv.restrictNormalHom E
  have hρ : orderOf (ρ σ) ≠ 1 := by
    intro he
    exact hx ((σ.restrictNormal_commutes E y).symm.trans
      (congrArg (algebraMap E A) (DFunLike.congr_fun (orderOf_eq_one_iff.mp he) y)))
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hρ
  have : Fact p.Prime := ⟨hp⟩
  let m := orderOf (ρ σ) / p
  let n := m * (p - 1)
  have ho : orderOf (ρ (σ ^ n)) = p := by
    have hp₁ := hp.one_lt
    have hcop : p.Coprime (p - 1) :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw [map_pow, pow_mul, orderOf_pow' _ (by omega : p - 1 ≠ 0),
      orderOf_pow_orderOf_div (orderOf_pos _).ne' hd, hcop.gcd_eq_one, Nat.div_one]
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A p
  have hfix : (σ ^ n) ζ = ζ := by rw [pow_mul]; exact fixes_roots _ hp hζ
  have hi : IsIntegral ℤ ζ :=
    IsIntegral.of_pow hp.pos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  have hζ' : IsPrimitiveRoot (⟨ζ, hi⟩ : 𝓞 A) p :=
    ⟨RingOfIntegers.ext hζ.pow_eq_one, fun i he ↦
      hζ.dvd_of_pow_eq_one i (congrArg RingOfIntegers.val he)⟩
  obtain ⟨u, hu, hpu⟩ := integral_eigenvector
    (exists_eigenvector (σ ^ n) _ hp ho (algebraMap E A)
      (fun x ↦ (σ ^ n).restrictNormal_commutes E x) hζ hfix)
  exact ⟨n, p, ⟨ζ, hi⟩, u, hp, hζ', hfix, hu, hpu⟩

end Nyll.NeukirchUchida.ArithmeticPlaces
