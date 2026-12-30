/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Orbit
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Pro-p elements and the bottom of the cyclotomic tower

Powers of a pro-p element can be used to test membership in open subgroups.
In particular such an element acts trivially on the p-th roots of unity.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Cyclotomic

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
    {p : ℕ} {g : G} {J : OpenSubgroup G}

/-- The positive powers of `g` indexed by powers of `p` approach the identity. -/
def IsPElement (p : ℕ) (g : G) : Prop :=
  ∀ J : OpenSubgroup G, ∃ i : ℕ, g ^ (p ^ i) ∈ J

theorem IsPElement.map (h : IsPElement p g) (φ : G ≃ₜ* G') : IsPElement p (φ g) := by
  intro J
  obtain ⟨i, hi⟩ := h (J.comap φ.toMulEquiv.toMonoidHom (map_continuous φ))
  exact ⟨i, by rw [← map_pow]; exact hi⟩

theorem IsPElement.pow (h : IsPElement p g) (n : ℕ) : IsPElement p (g ^ n) := by
  intro J
  obtain ⟨i, hi⟩ := h J
  exact ⟨i, by rw [pow_right_comm]; exact J.pow_mem hi _⟩

theorem IsPElement.mem_of_pow (h : IsPElement p g) {i : ℕ} (hcop : i.Coprime p)
    (hi : g ^ i ∈ J) : g ∈ J := by
  obtain ⟨n, hn⟩ := h J
  have e := congrArg (g ^ ·) (Nat.gcd_eq_gcd_ab i (p ^ n))
  rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast,
    (hcop.pow_right n).gcd_eq_one, pow_one] at e
  rw [e]
  exact J.mul_mem (J.zpow_mem hi _) (J.zpow_mem hn _)

theorem IsPElement.dvd_of_pow_mem (h : IsPElement p g) (hp : p.Prime) (hg : g ∉ J)
    (i : ℕ) (hi : g ^ i ∈ J) : p ∣ i := by
  by_contra hnd
  exact hg (h.mem_of_pow (hp.coprime_iff_not_dvd.mpr hnd).symm hi)

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {σ : Gal(A/K)}

/-- The exponent of the action on `μₚ` divides `p - 1`. -/
theorem fixes_pred_pow (σ : Gal(A/K)) (hp : p.Prime) : Fixes (σ ^ (p - 1)) p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro z hz
  by_cases h : z = 1
  · rw [h, map_one]
  have hr : IsPrimitiveRoot z p := by
    rw [IsPrimitiveRoot.iff_orderOf]
    exact ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hz)).resolve_left
      (mt orderOf_eq_one_iff.mp h)
  obtain ⟨i, -, hi, hei⟩ := hr.isPrimitiveRoot_iff.mp (hr.map_of_injective σ.injective)
  have he (n : ℕ) : (σ ^ n) z = z ^ (i ^ n) := by
    induction n with
    | zero => simp only [pow_zero, AlgEquiv.one_apply, pow_one]
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, ← hei, ← pow_mul, pow_succ' i]
  have hc := Nat.ModEq.pow_totient hi
  rw [Nat.totient_prime hp] at hc
  rw [he, pow_eq_pow_of_modEq hc hz, pow_one]

theorem IsPElement.fixes_prime [Algebra.IsIntegral K A] (h : IsPElement p σ) (hp : p.Prime) :
    Fixes σ p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact mem_rootStabilizer.mp (h.mem_of_pow
    ((Nat.coprime_self_sub_left hp.one_le).mpr (Nat.coprime_one_left _))
    (mem_rootStabilizer.mpr (fixes_pred_pow σ hp)))

/-- Even without a pro-p hypothesis the square acts trivially on fourth roots. -/
theorem fixes_sq (σ : Gal(A/K)) : Fixes (σ ^ 2) 4 := by
  intro z hz
  have e : σ (z ^ 2) = z ^ 2 := by
    simpa only [show 2 - 1 = (1 : ℕ) by rfl, pow_one] using
      fixes_pred_pow σ Nat.prime_two (z ^ 2) (by rw [← pow_mul]; exact hz)
  rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at e
  rw [pow_two, AlgEquiv.mul_apply]
  rcases e with e | e
  · rw [e, e]
  · rw [e, map_neg, e, neg_neg]

end Nyll.NeukirchUchida.Cyclotomic
