/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.ProP

/-!
# A purely group-theoretic test for the p-adic cyclotomic action

If two pro-p elements satisfy a nontrivial power relation and an open subgroup
separates the conjugator from the conjugated element, the exponent determines
the action on all p-power roots of unity on both sides of an isomorphism. At
two we require the conjugated element to be a square to exclude inversion.
-/

public section

namespace Nyll.NeukirchUchida.Cyclotomic

variable {G : Type*} [Group G] [TopologicalSpace G] {σ τ : G} {a b p n m r : ℕ}
    {J : OpenSubgroup G}

theorem PowerCongruence.reduce (h : PowerCongruence σ τ a m) (d : n ∣ m)
    (he : a ≡ b [MOD n]) : PowerCongruence σ τ b n := by
  refine closure_mono ?_ h
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, (hi.of_dvd d).trans he, rfl⟩

variable [IsTopologicalGroup G]

theorem PowerCongruence.pow_target (h : PowerCongruence σ τ a m) (i : ℕ) :
    PowerCongruence σ (τ ^ i) a m := by
  change MulAut.conj σ (τ ^ i) ∈ _
  rw [map_pow]
  refine map_mem_closure (f := fun x : G ↦ x ^ i) (continuous_id.pow i) h ?_
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, hj, pow_right_comm ..⟩

theorem PowerCongruence.pow_conjugator (h : PowerCongruence σ τ a m) (i : ℕ) :
    PowerCongruence (σ ^ i) τ (a ^ i) m := by
  induction i with
  | zero => exact .of_eq (by simp only [pow_zero, one_mul, inv_one, mul_one, pow_one])
  | succ i ih =>
    have e : σ ^ (i + 1) * τ * (σ ^ (i + 1))⁻¹ = σ ^ i * (σ * τ * σ⁻¹) * (σ ^ i)⁻¹ := by
      rw [pow_succ, mul_inv_rev]
      simp only [mul_assoc]
    unfold PowerCongruence at *
    rw [e, ← closure_closure]
    have hc : Continuous (fun t : G ↦ σ ^ i * t * (σ ^ i)⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    refine map_mem_closure (f := fun t : G ↦ σ ^ i * t * (σ ^ i)⁻¹) hc h ?_
    rintro _ ⟨b, hb, rfl⟩
    change MulAut.conj (σ ^ i) (τ ^ b) ∈ _
    rw [map_pow]
    refine map_mem_closure (f := fun x : G ↦ x ^ b) (continuous_id.pow b) ih ?_
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j * b, by rw [pow_succ]; exact hj.mul hb, pow_mul ..⟩

/-- On the first layer a power relation between pro-p elements has trivial
exponent as soon as the conjugated element is detected in a finite quotient. -/
theorem PowerCongruence.modEq_one (h : PowerCongruence σ τ a p) (hp : p.Prime)
    (hs : IsPElement p σ) (ht : IsPElement p τ) (hτ : τ ∉ J) : a ≡ 1 [MOD p] := by
  let V := J.comap (MulAut.conj τ⁻¹).toMonoidHom
    (show Continuous (fun g : G ↦ τ⁻¹ * g * (τ⁻¹)⁻¹) from
      (continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨k, hk⟩ := hs (J ⊓ V)
  have hv : τ⁻¹ * σ ^ (p ^ k) * (τ⁻¹)⁻¹ ∈ J := hk.2
  rw [inv_inv] at hv
  let U := (fun g ↦ τ⁻¹ * g) ⁻¹' (J : Set G)
  have ho : IsOpen U := J.isOpen.preimage (continuous_const.mul continuous_id)
  have hm : σ ^ (p ^ k) * τ * (σ ^ (p ^ k))⁻¹ ∈ U := by
    change τ⁻¹ * _ ∈ J
    rw [← mul_assoc, ← mul_assoc]
    exact J.mul_mem hv (J.inv_mem hk.1)
  obtain ⟨_, hg, i, hi, rfl⟩ := mem_closure_iff.mp (h.pow_conjugator (p ^ k)) _ ho hm
  have hpow : a ^ (p ^ k) ≡ a [MOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card_pow]
  apply (hi.trans hpow).symm.trans
  change τ⁻¹ * τ ^ i ∈ J at hg
  cases i with
  | zero =>
    rw [pow_zero, mul_one] at hg
    exact False.elim (hτ (J.inv_mem_iff.mp hg))
  | succ i =>
    rw [pow_succ', inv_mul_cancel_left] at hg
    exact (ht.dvd_of_pow_mem hp hτ i hg).modEq_zero_nat.add_right 1

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    {σ τ : Gal(A/K)} {J : OpenSubgroup Gal(A/K)}

/-- A group-theoretic criterion for agreement of the cyclotomic actions on
both fields. Only subgroup membership and power relations are required. -/
theorem PowerCongruence.detect_proP (h : PowerCongruence σ τ a (p ^ (n + 1)))
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (hp : p.Prime)
    (h₀ : PowerCongruence σ τ b (p ^ r)) (hb : ¬b ≡ 1 [MOD p ^ r])
    (hs : IsPElement p σ) (ht : IsPElement p τ) (h₂ : p = 2 → ∃ η, τ = η ^ 2)
    (hσ : σ ∈ J) (hτ : τ ∉ J) :
    (∀ z : A, z ^ (p ^ (n + 1)) = 1 → σ z = z ^ a) ∧
      ∀ z : B, z ^ (p ^ (n + 1)) = 1 → φ σ z = z ^ a := by
  have d : p ∣ p ^ (n + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
  have hs' := hs.fixes_prime hp
  have ht' := ht.fixes_prime hp
  have he := (h.reduce d (Nat.ModEq.refl _)).modEq_one hp hs ht hτ
  obtain ⟨u, hsu, htu, hu⟩ :=
    (h.reduce d he).exists_moved hp hs' ht' hσ (ht.dvd_of_pow_mem hp hτ)
  refine h.detect φ hp h₀ hb hs' ((hs.map φ).fixes_prime hp) ht' ((ht.map φ).fixes_prime hp)
    ?_ ?_ (by rw [map_pow, hsu]) htu hu
  · intro h2
    obtain ⟨η, rfl⟩ := h₂ h2
    exact fixes_sq η
  · intro h2
    obtain ⟨η, rfl⟩ := h₂ h2
    rw [map_pow]
    exact fixes_sq (φ η)

end Nyll.NeukirchUchida.Cyclotomic
