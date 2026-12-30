/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.KummerDescent
public import Nyll.NeukirchUchida.Positive.PowerSeparation
public import Mathlib.Data.Nat.Factorization.Basic

/-! # A single pair of exponents from all the cyclotomic characters -/

public section

namespace Nyll.NeukirchUchida.Positive

open WithZero

variable {k F A : Type*} [Field k] [Field F] [Field A] {p : ℕ} [Fact p.Prime]

/-- Multiplication by `d` turns the action on every group of roots of
unity of order prime to `p` into the same integer exponent `r`. -/
def Exponents (p : ℕ) (σ : A ≃+* A) (d r : ℤ) : Prop :=
  ∀ n : ℕ, p.Coprime n → ∃ a : ℕ, a.Coprime n ∧
    (∀ ζ : A, ζ ^ n = 1 → σ ζ = ζ ^ a) ∧ (n : ℤ) ∣ (a : ℤ) * d - r

variable {σ : A ≃+* A} {d r : ℤ}

/-- The order of one transcendental element and its image suffices for
every modulus. All further coordinates use the same two integers. -/
theorem exponents_of_order [Algebra k F] [Algebra.EssFiniteType k F]
    [CharP F p] [Algebra F A] [IsAlgClosure F A]
    (hσ : ∀ (g : Gal(A/F)) (u : A), σ (g u) = g (σ u))
    {x y : F} (hx : Transcendental k x) (he : σ (algebraMap F A x) = algebraMap F A y) :
    ∃ d r : ℤ, d ≠ 0 ∧ Exponents p σ d r := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  have : CharP A p := charP_of_injective_ringHom (algebraMap F A).injective p
  obtain ⟨v, hv⟩ := exists_order hx
  have hy : y ≠ 0 := fun e ↦ (map_ne_zero σ).mpr ((map_ne_zero _).mpr hx.ne_zero)
    (by rw [he, e, map_zero])
  refine ⟨log (v x), log (v y), hv, fun n hn ↦ ?_⟩
  have := neZero_cast A hn
  obtain ⟨a, ha, hζ⟩ := KummerAction.cyclotomic_exponent σ n
  obtain ⟨z, hz⟩ := kummer_comparison σ hσ hn hζ hx.ne_zero he
  have hv₀ (b : F) (hb : b ≠ 0) : v b ≠ 0 := ((isUnit_iff_ne_zero.mpr hb).map v).ne_zero
  refine ⟨a, ha, hζ, ?_⟩
  rw [hz, map_mul, log_mul (hv₀ _ (left_ne_zero_of_mul (hz ▸ hy)))
    (hv₀ _ (pow_ne_zero _ hx.ne_zero)), map_pow, map_pow, log_pow, log_pow, nsmul_eq_mul,
    nsmul_eq_mul, sub_add_cancel_right]
  exact dvd_neg.mpr (dvd_mul_right _ _)

/-- Recover an exact power identity over each finitely generated subfield. -/
theorem Exponents.pow_eq [Finite k] [CharP k p] [Algebra k F] [Algebra.EssFiniteType k F]
    [Algebra F A] [IsAlgClosure F A] (h : Exponents p σ d r)
    (hσ : ∀ (g : Gal(A/F)) (u : A), σ (g u) = g (σ u))
    {x y : F} (hx : x ≠ 0) (he : σ (algebraMap F A x) = algebraMap F A y) :
    y ^ d = x ^ r := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap k F).injective p
  have hy : y ≠ 0 := fun e ↦ (map_ne_zero σ).mpr ((map_ne_zero _).mpr hx)
    (by rw [he, e, map_zero])
  apply (div_eq_one_iff_eq (zpow_ne_zero r hx)).mp
  apply eq_one_of_primeTo_p_powers (k := k) (p := p)
    (div_ne_zero (zpow_ne_zero d hy) (zpow_ne_zero r hx))
  intro n hn
  obtain ⟨a, -, hζ, m, hm⟩ := h n hn
  obtain ⟨z, hz⟩ := kummer_comparison σ hσ hn hζ hx he
  refine ⟨z ^ d * x ^ m, ?_⟩
  rw [hz, mul_zpow, mul_div_assoc, ← zpow_natCast x a, ← zpow_mul, ← zpow_sub₀ hx,
    hm, zpow_mul' x, zpow_natCast, mul_pow, ← zpow_natCast z n, ← zpow_mul, zpow_mul',
    zpow_natCast]

/-- The prime-to-characteristic parts agree since each exponent on roots
of unity is invertible modulo its order. -/
theorem Exponents.normalize (h : Exponents p σ d r) (hd : d ≠ 0) :
    ∃ i j m : ℕ, m ≠ 0 ∧ d.natAbs = p ^ i * m ∧ r.natAbs = p ^ j * m := by
  have hp := Fact.out (p := p.Prime)
  have hdvd (n : ℕ) (hn : p.Coprime n) : n ∣ d.natAbs ↔ n ∣ r.natAbs := by
    obtain ⟨a, ha, -, he⟩ := h n hn
    rw [← Int.natCast_dvd, ← Int.natCast_dvd, ← ha.symm.isCoprime.dvd_mul_left_iff]
    exact ⟨fun h₁ ↦ (dvd_sub_right h₁).mp he, fun h₁ ↦ (dvd_sub_left h₁).mp he⟩
  have hr : r.natAbs ≠ 0 := fun he ↦ hd <| Int.natAbs_eq_zero.mp <|
    eq_zero_of_coprime_dvd (p := p) fun n hn ↦ (hdvd n hn).mpr (he.symm ▸ dvd_zero _)
  obtain ⟨i, m, hm, hi⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_ne_zero.mpr hd) p hp.ne_one
  obtain ⟨j, l, hl, hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr p hp.ne_one
  have hm' := hp.coprime_iff_not_dvd.mpr hm
  have hl' := hp.coprime_iff_not_dvd.mpr hl
  have he : m = l := by
    apply Nat.dvd_antisymm
    · apply (hm'.symm.pow_right j).dvd_of_dvd_mul_left
      rw [← hj, ← hdvd m hm', hi]
      exact dvd_mul_left _ _
    · apply (hl'.symm.pow_right i).dvd_of_dvd_mul_left
      rw [← hi, hdvd l hl', hj]
      exact dvd_mul_left _ _
  exact ⟨i, j, m, fun he ↦ hm (he.symm ▸ dvd_zero p), hi, he.symm ▸ hj⟩

end Nyll.NeukirchUchida.Positive
