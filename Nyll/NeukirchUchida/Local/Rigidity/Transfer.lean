/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Scaled

/-! # Transfer of the first-order error to a bounded additive map -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

open Polynomial IntermediateField

variable {E : Type*} [Field E] [Algebra E A] {z : A} {q : ℕ}

variable {ρ : ℝ} {a δ : A}

variable {f : A →+ A} {C : ℝ}

omit [IsUltrametricDist A] in
/-- Equivariance over the coefficient field forces preservation of all
its intermediate extensions, including non-normal ones. -/
theorem maps_intermediate [IsGalois E A] (hf : ∀ (g : Gal(A/E)) (x : A), f (g x) = g (f x))
    (F : IntermediateField E A) (w : A) (hw : w ∈ F) : f w ∈ F := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
  intro g hg
  rw [← hf, (mem_fixingSubgroup_iff F g).mp hg _ hw]

omit [IsUltrametricDist A] in
private theorem apply_error (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖)
    (g : Gal(A/E)) (hg : ∀ x, f (g x) = g (f x))
    {w x : A} {d : ℝ} (hw : ‖g w - w - x‖ ≤ d) :
    ‖g (f w) - f w - f x‖ ≤ C * d := by
  rw [← hg, ← map_sub, ← map_sub]
  exact (hb _).trans (mul_le_mul_of_nonneg_left hw hC)

/-- Apply the same pair of automorphisms before and after the bounded
map. The three first-order errors leave the scalar commutator. -/
theorem commutator_bound (g k : Gal(A/E))
    (hf : ∀ (g : Gal(A/E)) (x : A), f (g x) = g (f x))
    (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖) (ha : ‖a‖ ≤ 1)
    {w y : A} (hg : ‖g w - w - y‖ ≤ ρ * ‖y‖) (hk : ‖k w - w - a * y‖ ≤ ρ * ‖y‖)
    (hw : ‖k (f w) - f w - a * (g (f w) - f w)‖ ≤ ρ * C * ‖y‖) :
    ‖commutatorMap f a y‖ ≤ ρ * C * ‖y‖ := by
  have hx := apply_error hC hb g (hf g) hg
  have hy := apply_error hC hb k (hf k) hk
  rw [mul_left_comm, ← mul_assoc] at hx hy
  have he : commutatorMap f a y =
      (k (f w) - f w - a * (g (f w) - f w)) - (k (f w) - f w - f (a * y)) +
        a * (g (f w) - f w - f y) := by
    change f (a * y) - a * f y = _
    ring
  rw [he]
  exact error_add (error_sub hw hy) (error_mul ha hx)

end Nyll.NeukirchUchida.Local.Rigidity
