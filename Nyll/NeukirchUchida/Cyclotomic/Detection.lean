/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Torsion

/-!
# A nontrivial power relation bounds the action on roots of unity

If the conjugation exponent differs from one modulo `p^r`, the period of
every root under the conjugated element divides `p^r`. An elementary
torsion argument then shows that the periods are all one.
-/

public section

namespace Nyll.NeukirchUchida.Cyclotomic

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {p n a b r : ℕ} {σ τ : Gal(A/K)}

theorem commute_on_root (σ τ : Gal(A/K)) [NeZero n] {z : A} (hz : z ^ n = 1) :
    σ (τ z) = τ (σ z) := by
  obtain ⟨i, hi⟩ := map_rootsOfUnity_eq_pow_self σ.toAlgHom (rootsOfUnity.mkOfPowEq z hz)
  obtain ⟨j, hj⟩ := map_rootsOfUnity_eq_pow_self τ.toAlgHom (rootsOfUnity.mkOfPowEq z hz)
  change σ z = z ^ i at hi
  change τ z = z ^ j at hj
  rw [hi, hj, map_pow, map_pow, hi, hj, pow_right_comm]

/-- A nontrivial conjugation exponent bounds every period on the tower by a
fixed power of `p`. The conjugated element must act trivially at exponent `p`. -/
theorem PowerCongruence.bounded_period [Algebra.IsIntegral K A]
    (h : PowerCongruence σ τ a (p ^ r)) (hp : p.Prime) (ha : ¬a ≡ 1 [MOD p ^ r])
    (ht : Fixes τ p) (n : ℕ) : Fixes (τ ^ (p ^ r)) (p ^ n) := by
  intro z hz
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨i, hi, he⟩ := h.exists_apply z
  change σ (τ (σ.symm z)) = (τ ^ i) z at he
  have hroot : σ.symm z ^ (p ^ n) = 1 := by rw [← map_pow, hz, map_one]
  rw [commute_on_root σ τ hroot, σ.apply_symm_apply] at he
  cases i with
  | zero =>
    rw [pow_zero, AlgEquiv.one_apply] at he
    rw [AlgEquiv.coe_pow, Function.iterate_fixed he]
  | succ i =>
    rw [pow_succ', AlgEquiv.mul_apply, τ.injective.eq_iff] at he
    have hd : MulAction.period τ z ∣ i :=
      MulAction.pow_smul_eq_iff_period_dvd.mp he.symm
    have hdn : MulAction.period τ z ∣ p ^ n :=
      MulAction.pow_smul_eq_iff_period_dvd.mp (ht.pow_prime_power hp.ne_zero n z hz)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdn
    change τ ^ (p ^ r) • z = z
    apply MulAction.pow_smul_eq_iff_period_dvd.mpr
    rw [hj] at hd ⊢
    apply pow_dvd_pow
    by_contra! hlt
    have hd' : p ^ r ∣ i := (pow_dvd_pow p hlt.le).trans hd
    exact ha (hi.symm.trans (hd'.modEq_zero_nat.add_right 1))

/-- A single nontrivial power congruence implies triviality on the entire tower.
At `p = 2` the fourth roots remove the possibility of inversion. -/
theorem PowerCongruence.fixes_tower [IsAlgClosure K A]
    (h : PowerCongruence σ τ a (p ^ r)) (hp : p.Prime) (ha : ¬a ≡ 1 [MOD p ^ r])
    (ht : Fixes τ p) (ht₄ : p = 2 → Fixes τ 4) :
    ∀ n : ℕ, Fixes τ (p ^ n) :=
  Fixes.of_bounded_period hp ht ht₄ r (h.bounded_period hp ha ht)

/-- A nontrivial congruence suffices to detect every higher cyclotomic exponent
on both fields, starting with compatibility only at the bottom level. -/
theorem PowerCongruence.detect [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    (h : PowerCongruence σ τ a (p ^ (n + 1))) (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (hp : p.Prime)
    (h₀ : PowerCongruence σ τ b (p ^ r)) (hb : ¬b ≡ 1 [MOD p ^ r])
    (hs : Fixes σ p) (hs' : Fixes (φ σ) p) (ht : Fixes τ p) (ht' : Fixes (φ τ) p)
    (ht₄ : p = 2 → Fixes τ 4) (ht₄' : p = 2 → Fixes (φ τ) 4)
    {u : A} (hsu : σ (u ^ p) = u ^ p) (htu : τ (u ^ p) = u ^ p) (hu : τ u ≠ u) :
    (∀ z : A, z ^ (p ^ (n + 1)) = 1 → σ z = z ^ a) ∧
      ∀ z : B, z ^ (p ^ (n + 1)) = 1 → φ σ z = z ^ a :=
  h.both φ hp hs hs' (h₀.fixes_tower hp hb ht ht₄ _) ((h₀.map φ).fixes_tower hp hb ht' ht₄' _)
    hsu htu hu

end Nyll.NeukirchUchida.Cyclotomic
