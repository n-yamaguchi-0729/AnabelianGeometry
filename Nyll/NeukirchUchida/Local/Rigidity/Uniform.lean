/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Transfer
public import Nyll.NeukirchUchida.Local.Rigidity.TwoDirections

/-! # A commutator bound independent of the finite level -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

open Polynomial IntermediateField

variable {E : Type*} [Field E] [Algebra E A] {z : A} {q : ℕ}

variable {p : ℕ}

omit [IsUltrametricDist A] in
private theorem scale_bound {ρ : ℝ} (h : PowerGap E z (p ^ 2)) (hp : p.Prime)
    (hρ : 0 < ρ) (hρ' : ρ < 1) {d : E} (hd : ‖algebraMap E A d‖ = ρ) :
    ‖algebraMap E A (d ^ 2)‖ ≤ ρ * ‖z‖ := by
  have hδ : ‖algebraMap E A (d ^ 2)‖ = ρ ^ 2 := by rw [map_pow, norm_pow, hd]
  have hh := h.gap (d ^ 2) (by rw [hδ]; exact pow_lt_one₀ hρ.le hρ' (by decide))
  rw [hδ] at hh
  have hq : 2 ≤ p ^ 2 := hp.two_le.trans (Nat.le_self_pow (by decide) p)
  have he : ρ ≤ ‖z‖ := le_of_pow_le_pow_left₀ (pow_ne_zero _ hp.ne_zero) h.pos.le
    ((pow_le_pow_of_le_one hρ.le hρ'.le hq).trans hh)
  rw [hδ, pow_two]
  exact mul_le_mul_of_nonneg_left he hρ.le

/-- Uniform bound at a finite level. The constant depends on the
translation scale, independent of the absolute ramification index. -/
theorem uniform_bound [IsSepClosed A] [IsGalois E A]
    (hp : p.Prime) (hp' : ‖(p : A)‖ < 1) {π : E} (hπ : Parameter E A π)
    (f : A →+ A) (hf : ∀ (g : Gal(A/E)) (x : A), f (g x) = g (f x))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖)
    (a y d : E) (ha : ‖algebraMap E A a‖ ≤ 1)
    (hd₀ : 0 < ‖algebraMap E A d‖) (hd : ‖algebraMap E A d‖ < 1)
    (hs : ‖(p : A)‖ ≤ ‖algebraMap E A d‖ ^ (3 * p ^ 2)) :
    ‖commutatorMap f (algebraMap E A a) (algebraMap E A y)‖ ≤
      ‖algebraMap E A d‖ * C * ‖algebraMap E A y‖ := by
  let ρ := ‖algebraMap E A d‖
  let δ := algebraMap E A (d ^ 2)
  have hδ : ‖δ‖ = ρ ^ 2 := by unfold δ ρ; rw [map_pow, norm_pow]
  have hδ₀ : 0 < ‖δ‖ := hδ.symm ▸ pow_pos hd₀ _
  have hδ₁ : ‖δ‖ < 1 := by rw [hδ]; exact pow_lt_one₀ hd₀.le hd (by decide)
  have hδ' : d ^ 2 ≠ 0 := fun hh ↦ norm_pos_iff.mp hδ₀ (by unfold δ; rw [hh, map_zero])
  have ht : ‖(p : A)‖ ≤ (ρ * ‖δ‖) ^ (p ^ 2) := by
    rw [hδ, ← pow_succ' ρ 2, ← pow_mul]
    exact hs
  obtain ⟨z, g, k, hz, he, hg, hk⟩ := two_translations hp hp' hπ a (d ^ 2) ha
    hδ' hδ₁ (mul_pos hd₀ hδ₀) ht
  have hi := (normal_iff.mp (inferInstance : Normal E A) z).1
  obtain ⟨w, h₁, h₂, h₃⟩ := hz.scaled hi he g k ha hd₀.le hd (d ^ 2) rfl
    (norm_pos_iff.mp hδ₀) (scale_bound hz hp hd₀ hd rfl) hg hk y f
    (maps_intermediate hf E⟮z⟯) hb
  exact commutator_bound g k hf hC hb ha h₁ h₂ h₃

end Nyll.NeukirchUchida.Local.Rigidity
