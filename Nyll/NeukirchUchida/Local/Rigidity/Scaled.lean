/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Difference
public import Mathlib.Tactic.FieldSimp

/-! # Testing scalar commutators on the translated generator -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

open Polynomial IntermediateField

variable {E : Type*} [Field E] [Algebra E A] {z : A} {q : ℕ}

variable {ρ : ℝ} {a δ : A}

omit [IsUltrametricDist A] in
private theorem scaled_error {s x y : A} (hδ : δ ≠ 0)
    (h : ‖x - (z + s * δ)‖ ≤ ρ * ‖δ‖) :
    ‖y / δ * x - y / δ * z - s * y‖ ≤ ρ * ‖y‖ := by
  have he : y / δ * x - y / δ * z - s * y = y / δ * (x - (z + s * δ)) := by
    rw [mul_sub, mul_add, mul_left_comm _ s, div_mul_cancel₀ _ hδ, ← sub_sub]
  rw [he, norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  rw [norm_div, mul_left_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hδ)]

/-- Scalar multiplication in the coefficient field turns the two
translations of the generator into approximations of any two elements
with prescribed ratio. -/
theorem PowerGap.scaled (h : PowerGap E z q) (hi : IsIntegral E z)
    (hd : (minpoly E z).natDegree = q) (g k : Gal(A/E))
    (ha : ‖a‖ ≤ 1) (hρ : 0 ≤ ρ) (hlt : ρ < 1)
    (d : E) (hd₀ : algebraMap E A d = δ) (hδ₀ : δ ≠ 0) (hδ : ‖δ‖ ≤ ρ * ‖z‖)
    (hg : ‖g z - (z + δ)‖ ≤ ρ * ‖δ‖) (hk : ‖k z - (z + a * δ)‖ ≤ ρ * ‖δ‖)
    (y : E) (f : A →+ A) (hf : ∀ w, w ∈ E⟮z⟯ → f w ∈ E⟮z⟯)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖) :
    ∃ w : A, ‖g w - w - algebraMap E A y‖ ≤ ρ * ‖algebraMap E A y‖ ∧
      ‖k w - w - a * algebraMap E A y‖ ≤ ρ * ‖algebraMap E A y‖ ∧
      ‖k (f w) - f w - a * (g (f w) - f w)‖ ≤ ρ * C * ‖algebraMap E A y‖ := by
  let w := algebraMap E A (y / d) * z
  have hw : w ∈ E⟮z⟯ := (E⟮z⟯).mul_mem ((E⟮z⟯).algebraMap_mem (y / d))
    (mem_adjoin_simple_self E z)
  refine ⟨w, ?_, ?_, ?_⟩
  · unfold w
    rw [map_mul, g.commutes, map_div₀, hd₀]
    have he := scaled_error (y := algebraMap E A y) (s := 1) hδ₀
      (show ‖g z - (z + 1 * δ)‖ ≤ _ by rw [one_mul]; exact hg)
    rwa [one_mul] at he
  · unfold w
    rw [map_mul, k.commutes, map_div₀, hd₀]
    exact scaled_error hδ₀ hk
  have he := h.difference hi hd g k ha hρ hlt hδ hg hk (hf w hw)
  refine he.trans ((mul_le_mul_of_nonneg_left (hb w)
    (mul_nonneg hρ (div_nonneg (norm_nonneg _) h.pos.le))).trans_eq ?_)
  unfold w
  rw [map_div₀, hd₀, norm_mul, norm_div]
  have hz := h.pos.ne'
  have hd' := norm_ne_zero_iff.mpr hδ₀
  field_simp

end Nyll.NeukirchUchida.Local.Rigidity
