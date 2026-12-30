/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Transfer
public import Mathlib.Data.Nat.Choose.Dvd

/-!
# Removing finite torsion in the cyclotomic action

An automorphism trivial on the first group of roots (on fourth roots at two)
cannot have nontrivial finite `p`-power order on the full tower. We prove this
by lifting one root at a time and computing the orbit of the lift.
-/

public section

namespace Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {p m : ℕ} {τ : Gal(A/K)}

theorem Fixes.pow (h : Fixes τ m) (i : ℕ) : Fixes (τ ^ i) m := by
  intro z hz
  rw [AlgEquiv.coe_pow, Function.iterate_fixed (h z hz)]

/-- Triviality on `p`-th roots implies that the period of any `p^n`-th root
is a power of `p`. -/
theorem Fixes.pow_prime_power (h : Fixes τ p) (hp : p ≠ 0) (n : ℕ) :
    Fixes (τ ^ (p ^ n)) (p ^ n) := by
  induction n with
  | zero =>
    intro z hz
    rw [pow_zero, pow_one] at hz
    rw [hz, map_one]
  | succ n ih =>
    intro z hz
    have hz₀ : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_ne_zero _ hp)] at hz
      exact zero_ne_one hz
    let δ := τ ^ (p ^ n)
    have he : δ (z ^ p) = z ^ p := ih _ (by rwa [← pow_mul, ← pow_succ'])
    have hr : (δ z / z) ^ p = 1 := by
      rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ hz₀)]
    have hm : δ z = (δ z / z) * z := (div_mul_cancel₀ _ hz₀).symm
    rw [pow_succ, pow_mul, pow_apply_of_fixed_ratio hm (h.pow _ _ hr), hr, one_mul]

private theorem orbit_lift {v r s : A} (hv : τ v = r * v) (hr : τ r = s * r)
    (hs : τ s = s) (i : ℕ) :
    (τ ^ i) v = s ^ i.choose 2 * r ^ i * v := by
  induction i with
  | zero => simp only [pow_zero, AlgEquiv.one_apply, Nat.choose_zero_succ, mul_one, one_mul]
  | succ i ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_mul, map_pow, map_pow, hs, hr, hv,
      Nat.choose_succ_succ i 1, Nat.choose_one_right, pow_add, pow_succ, mul_pow]
    ac_rfl

/-- A `p`-torsion action on the root tower is trivial in the principal subgroup. -/
theorem Fixes.of_pow_prime [IsAlgClosure K A] (hp : p.Prime)
    (h : Fixes τ p) (h₄ : p = 2 → Fixes τ 4)
    (hpow : ∀ n : ℕ, Fixes (τ ^ p) (p ^ n)) : ∀ n : ℕ, Fixes τ (p ^ n) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  intro n
  induction n with
  | zero =>
    intro z hz
    rw [pow_zero, pow_one] at hz
    rw [hz, map_one]
  | succ n ih =>
    intro z hz
    obtain ⟨v, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hp.pos
    have hv : v ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.ne_zero, zero_pow (pow_ne_zero _ hp.ne_zero)] at hz
      exact zero_ne_one hz
    let r := τ v / v
    let s := τ r / r
    have hr : r ≠ 0 := div_ne_zero ((map_ne_zero τ).mpr hv) hv
    have hvr : τ v = r * v := (div_mul_cancel₀ _ hv).symm
    have hrs : τ r = s * r := (div_mul_cancel₀ _ hr).symm
    have hrp : (r ^ p) ^ p = 1 := by
      have he := ih ((v ^ p) ^ p) (by rwa [← pow_mul, ← pow_succ'])
      unfold r
      rw [div_pow, div_pow, ← map_pow, ← map_pow, he, div_self (pow_ne_zero _ (pow_ne_zero _ hv))]
    have hsp : s ^ p = 1 := by
      unfold s
      rw [div_pow, ← map_pow, h _ hrp, div_self (pow_ne_zero _ hr)]
    have hc : s ^ p.choose 2 = 1 := by
      by_cases he : p = 2
      · have hrr : τ r = r := h₄ he r (by rw [he] at hrp; rwa [← pow_mul] at hrp)
        unfold s
        rw [hrr, div_self hr, one_pow]
      · have hlt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm he)
        obtain ⟨j, hj⟩ := hp.dvd_choose_self two_ne_zero hlt
        rw [hj, pow_mul, hsp, one_pow]
    have he := hpow (n + 2) v (by rwa [pow_succ, mul_comm, pow_mul])
    rw [orbit_lift hvr hrs (h _ hsp), hc, one_mul, mul_eq_right₀ hv] at he
    rw [map_pow, hvr, mul_pow, he, one_mul]

/-- A uniform bound on the `p`-parts of the periods suffices on the entire tower. -/
theorem Fixes.of_bounded_period [IsAlgClosure K A] (hp : p.Prime)
    (h : Fixes τ p) (h₄ : p = 2 → Fixes τ 4) (k : ℕ)
    (hpow : ∀ n : ℕ, Fixes (τ ^ (p ^ k)) (p ^ n)) : ∀ n : ℕ, Fixes τ (p ^ n) := by
  induction k with
  | zero => simpa only [pow_zero, pow_one] using hpow
  | succ k ih =>
    apply ih
    exact Fixes.of_pow_prime hp (h.pow _) (fun e ↦ (h₄ e).pow _)
      (by simpa only [pow_succ, pow_mul] using hpow)

end Nyll.NeukirchUchida.Cyclotomic
