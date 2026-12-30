/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Squares

/-!
# Reading the cyclotomic action from a conjugation relation

A conjugate of `τ` lying in a congruence class of powers of `τ` determines the
action of the conjugator on a finite group of roots of unity. A moved radical
detects a primitive root, so that the action can be tested on one element.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Cyclotomic

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
    {a m : ℕ}

/-- Profinite conjugation by a power with specified residue modulo `m`. -/
def PowerCongruence (σ τ : G) (a m : ℕ) : Prop :=
  σ * τ * σ⁻¹ ∈ closure {g | ∃ i : ℕ, i ≡ a [MOD m] ∧ τ ^ i = g}

theorem PowerCongruence.of_eq {σ τ : G} (h : σ * τ * σ⁻¹ = τ ^ a) :
    PowerCongruence σ τ a m :=
  subset_closure ⟨a, Nat.ModEq.refl _, h.symm⟩

/-- The power relation survives transport along a continuous group isomorphism. -/
theorem PowerCongruence.map {σ τ : G} (h : PowerCongruence σ τ a m) (φ : G ≃ₜ* G') :
    PowerCongruence (φ σ) (φ τ) a m := by
  unfold PowerCongruence at *
  rw [← map_inv, ← map_mul, ← map_mul]
  refine map_mem_closure (map_continuous φ) h ?_
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, hi, (map_pow φ τ i).symm⟩

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {σ τ : Gal(A/K)} {p : ℕ}

/-- Approximate the conjugation relation exactly on a prescribed algebraic element. -/
theorem PowerCongruence.exists_apply [Algebra.IsIntegral K A]
    (h : PowerCongruence σ τ a m) (v : A) :
    ∃ i : ℕ, i ≡ a [MOD m] ∧ (σ * τ * σ⁻¹) v = (τ ^ i) v := by
  let γ := σ * τ * σ⁻¹
  let U := (fun g ↦ γ⁻¹ * g) ⁻¹' (MulAction.stabilizer Gal(A/K) v : Set Gal(A/K))
  have ho : IsOpen U :=
    (stabilizer_isOpen_of_isIntegral v).preimage (continuous_const.mul continuous_id)
  have hγ : γ ∈ U := by
    change γ⁻¹ * γ ∈ MulAction.stabilizer Gal(A/K) v
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  obtain ⟨_, hv, i, hi, rfl⟩ := mem_closure_iff.mp h U ho hγ
  have he : γ.symm ((τ ^ i) v) = v := hv
  exact ⟨i, hi, (γ.symm_apply_eq.mp he).symm⟩

/-- The action on an eigenvector under successive powers of the automorphism. -/
theorem pow_apply_of_fixed_ratio {v r : A} (hv : τ v = r * v) (hr : τ r = r) (i : ℕ) :
    (τ ^ i) v = r ^ i * v := by
  induction i with
  | zero => rw [pow_zero, pow_zero, one_mul, AlgEquiv.one_apply]
  | succ i ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hr, hv, pow_succ, mul_assoc]

/-- Trivial action on the `m`-th roots of unity. -/
def Fixes (τ : Gal(A/K)) (m : ℕ) : Prop :=
  ∀ z : A, z ^ m = 1 → τ z = z

/-- Conjugation computes the action on a Kummer ratio. -/
theorem PowerCongruence.ratio [Algebra.IsIntegral K A] (h : PowerCongruence σ τ a m)
    (hτ : Fixes τ m) {v : A} (hv : v ≠ 0)
    (hs : σ (v ^ m) = v ^ m) (ht : τ (v ^ m) = v ^ m) :
    σ (τ v / v) = (τ v / v) ^ a := by
  let r := τ v / v
  let q := σ v / v
  have hr : r ^ m = 1 := by
    change (τ v / v) ^ m = 1
    rw [div_pow, ← map_pow, ht, div_self (pow_ne_zero _ hv)]
  have hq : q ^ m = 1 := by
    change (σ v / v) ^ m = 1
    rw [div_pow, ← map_pow, hs, div_self (pow_ne_zero _ hv)]
  have hrv : τ v = r * v := (div_mul_cancel₀ _ hv).symm
  have hqv : σ v = q * v := (div_mul_cancel₀ _ hv).symm
  have hm : τ (σ v) = r * σ v := by rw [hqv, map_mul, hτ q hq, hrv, mul_left_comm]
  obtain ⟨i, hi, e⟩ := h.exists_apply (σ v)
  change σ (τ (σ.symm (σ v))) = (τ ^ i) (σ v) at e
  rw [σ.symm_apply_apply, hrv, map_mul, pow_apply_of_fixed_ratio hm (hτ r hr),
    pow_eq_pow_of_modEq hi hr] at e
  exact mul_right_cancel₀ ((map_ne_zero σ).mpr hv) e

/-- A moved `p`-th root produces a primitive ratio at every higher power.
The conjugation exponent therefore gives the full cyclotomic action modulo
`p^(k+1)`. -/
theorem PowerCongruence.cyclotomic [IsAlgClosure K A] {k : ℕ}
    (h : PowerCongruence σ τ a (p ^ (k + 1))) (hp : p.Prime)
    (hτ : Fixes τ (p ^ (k + 1))) {u : A}
    (hs : σ (u ^ p) = u ^ p) (ht : τ (u ^ p) = u ^ p) (hm : τ u ≠ u) :
    ∀ z : A, z ^ (p ^ (k + 1)) = 1 → σ z = z ^ a := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u (pow_pos hp.pos k)
  have hu₀ : u ≠ 0 := fun e ↦ hm (by rw [e, map_zero])
  have hv₀ : v ≠ 0 := fun e ↦ hu₀ (by rw [← hv, e, zero_pow (pow_ne_zero _ hp.ne_zero)])
  have hpow : v ^ (p ^ (k + 1)) = u ^ p := by rw [pow_succ, pow_mul, hv]
  have hr : IsPrimitiveRoot (τ v / v) (p ^ (k + 1)) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    apply Nat.eq_prime_pow_of_dvd_least_prime_pow hp
    · rw [orderOf_dvd_iff_pow_eq_one, div_pow, ← map_pow, hv, div_eq_one_iff_eq hu₀]
      exact hm
    · rw [orderOf_dvd_iff_pow_eq_one, div_pow, ← map_pow, hpow, ht,
        div_self (pow_ne_zero _ hu₀)]
  have he := h.ratio hτ hv₀ (by rwa [hpow]) (by rwa [hpow])
  intro z hz
  obtain ⟨i, -, rfl⟩ := hr.eq_pow_of_pow_eq_one hz
  rw [map_pow, he, pow_right_comm]

end Nyll.NeukirchUchida.Cyclotomic
