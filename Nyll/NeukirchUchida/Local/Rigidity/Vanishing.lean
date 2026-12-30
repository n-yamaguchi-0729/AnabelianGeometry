/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Iteration

/-! # From a uniform estimate to scalar endomorphisms -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IntermediateField IsUltrametricDist

variable {K A : Type*} [Field K] [NontriviallyNormedField A] [IsUltrametricDist A]
    [Algebra K A] [IsGalois K A]
    {f : A →+ A} {C ρ θ : ℝ}

variable {p w : ℕ}

omit [IsUltrametricDist A] in
/-- A nonzero integer of norm strictly less than one forces mixed characteristic. -/
theorem charZero_of_small_cast (hp : ‖(p : A)‖ < 1) (hp₀ : (p : A) ≠ 0) : CharZero A := by
  obtain h | ⟨r, hr, h⟩ := CharP.exists' A
  · exact h
  have he : (p : A) ^ r = (p : A) := map_natCast (frobenius A r) p
  have hl : ‖(p : A)‖ ^ r < ‖(p : A)‖ :=
    (pow_le_pow_of_le_one (norm_nonneg _) hp.le hr.out.two_le).trans_lt
      (by simpa only [pow_two, mul_one] using mul_lt_mul_of_pos_left hp (norm_pos_iff.mpr hp₀))
  rw [← norm_pow, he] at hl
  exact (lt_irrefl _ hl).elim

/-- In equal characteristic the admissible gains become arbitrarily
small. In mixed characteristic a single gain strictly less than one
suffices by iteration. -/
theorem vanish_of_gains [IsSepClosed A] (hp : ‖(p : A)‖ < 1) (hw : 0 < w)
    (hg : ∀ d : A, 0 < ‖d‖ → ‖d‖ < 1 → ‖(p : A)‖ ≤ ‖d‖ ^ w → Gain K A ‖d‖)
    (hf : LocallyEquivariant K f) (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖)
    (a : A) (ha : ‖a‖ ≤ 1) (y : A) : commutatorMap f a y = 0 := by
  by_cases hp₀ : (p : A) = 0
  · obtain ⟨t, ht, ht'⟩ := NormedField.exists_norm_lt_one A
    have ht₀ := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht'
    have hv := (ht₀.norm.mul_const C).mul_const ‖y‖
    rw [norm_zero, zero_mul, zero_mul] at hv
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply ge_of_tendsto hv
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn₀ : 0 < ‖t ^ n‖ := by rw [norm_pow]; exact pow_pos ht n
    have hn₁ : ‖t ^ n‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ ht.le ht' hn.ne'
    exact hg _ hn₀ hn₁ (by rw [hp₀, norm_zero]; exact pow_nonneg hn₀.le _) f C hf hC hb a ha y
  have := charZero_of_small_cast hp hp₀
  have : NeZero (p : A) := ⟨hp₀⟩
  have : NeZero (w : A) := ⟨Nat.cast_ne_zero.mpr hw.ne'⟩
  obtain ⟨d, hd⟩ := IsSepClosed.exists_pow_nat_eq (p : A) w
  have hv : ‖d‖ ^ w = ‖(p : A)‖ := by rw [← norm_pow, hd]
  have h₀ : 0 < ‖d‖ := norm_pos_iff.mpr (by
    intro h
    rw [h, zero_pow hw.ne'] at hd
    exact hp₀ hd.symm)
  have h₁ : ‖d‖ < 1 := lt_of_pow_lt_pow_left₀ w zero_le_one (by rwa [hv, one_pow])
  have hs : ‖(p : A)‖ ≤ ‖d‖ := by
    simpa only [pow_one] using hv.ge.trans (pow_le_pow_of_le_one h₀.le h₁.le hw)
  exact (hg d h₀ h₁ hv.ge).vanish h₀.le h₁ hs hf hC hb a ha y

omit [IsUltrametricDist A] in
/-- Commutation with integral scalars implies commutation with every scalar. -/
theorem scalar_of_integral (f : A →+ A)
    (h : ∀ a : A, ‖a‖ ≤ 1 → ∀ y, commutatorMap f a y = 0) (x : A) :
    f x = x * f 1 := by
  have hi (a : A) (ha : ‖a‖ ≤ 1) (y : A) : f (a * y) = a * f y :=
    sub_eq_zero.mp (h a ha y)
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · simpa only [mul_one] using hi x hx 1
  have hx₀ := norm_pos_iff.mp (zero_lt_one.trans hx)
  have he := hi x⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx.le) x
  rw [inv_mul_cancel₀ hx₀] at he
  rw [he, mul_inv_cancel_left₀ hx₀]

end Nyll.NeukirchUchida.Local.Rigidity
