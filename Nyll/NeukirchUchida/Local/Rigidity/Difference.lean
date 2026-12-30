/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Translation

/-! # Relative bounds for a pair of translations -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

open Polynomial IntermediateField

variable {E : Type*} [Field E] [Algebra E A] {z : A} {q : ℕ}

variable {ρ : ℝ} {a δ : A}

private theorem displacement {x s : A} (hρ : ρ ≤ 1) (hs : ‖s‖ ≤ ‖δ‖)
    (h : ‖x - (z + s)‖ ≤ ρ * ‖δ‖) : ‖x - z‖ ≤ ‖δ‖ := by
  have he := h.trans (mul_le_of_le_one_left (norm_nonneg _) hρ)
  rw [← sub_sub] at he
  simpa only [sub_add_cancel] using error_add he hs

/-- The two translated powers keep their relative first-order error.
The bound extends by orthogonality to the entire simple extension. -/
theorem PowerGap.difference (h : PowerGap E z q) (hi : IsIntegral E z)
    (hd : (minpoly E z).natDegree = q) (g k : Gal(A/E))
    (ha : ‖a‖ ≤ 1) (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hδ : ‖δ‖ ≤ ρ * ‖z‖)
    (hg : ‖g z - (z + δ)‖ ≤ ρ * ‖δ‖) (hk : ‖k z - (z + a * δ)‖ ≤ ρ * ‖δ‖)
    {w : A} (hw : w ∈ E⟮z⟯) :
    ‖k w - w - a * (g w - w)‖ ≤ ρ * (‖δ‖ / ‖z‖) * ‖w‖ := by
  have hg' := displacement hlt.le le_rfl hg
  have hk' := displacement hlt.le (error_mul ha le_rfl) hk
  have hd' : ‖δ‖ < ‖z‖ := hδ.trans_lt
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hlt h.pos)
  have he : ‖k z - g z‖ ≤ ρ * ‖z‖ := by
    simpa only [sub_sub_sub_cancel_right] using error_sub (hk'.trans hδ) (hg'.trans hδ)
  have ht : ‖k z - z - a * (g z - z)‖ ≤ ρ * ‖δ‖ := by
    rw [show k z - z - a * (g z - z) =
      k z - (z + a * δ) - a * (g z - (z + δ)) by ring]
    exact error_sub hk (error_mul ha hg)
  have hr := div_nonneg (norm_nonneg δ) h.pos.le
  apply h.extend hi hd g k a (mul_nonneg hρ hr) _ hw
  intro n
  rw [map_pow, map_pow]
  apply power_error ha hρ hr (norm_perturb (hg'.trans_lt hd'))
    (norm_perturb (hk'.trans_lt hd')) _ he
  · rw [mul_assoc, div_mul_cancel₀ _ h.pos.ne']
    exact ht
  rw [div_mul_cancel₀ _ h.pos.ne']
  exact hg'

end Nyll.NeukirchUchida.Local.Rigidity
