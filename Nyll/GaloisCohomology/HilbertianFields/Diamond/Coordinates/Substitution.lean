/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Coordinates.Cubic

/-!
# Invertibility of the cubic coordinate substitution

For a fourth parameter distinct from the three prescribed roots, the
value at the fourth parameter determines the leading coefficient once
the quadratic remainder is known. The inverse uses only scalars in the
ground field, so it also works over a polynomial algebra.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.Diamond.Coordinates

open MvPolynomial

variable {F A ι : Type*} [Field F] [CommRing A] [Algebra F A]

/-- The new coordinates consist of a value at `m` and the three remainder
coefficients in each block. -/
def transform (x : ι × Fin 4 → A) (m a b c : F) : ι ⊕ (ι × Fin 3) → A :=
  Sum.elim (fun i ↦ quadraticValue (remainder x a b c) m i +
    algebraMap F A ((m - a) * (m - b) * (m - c)) * x (i, 3)) (remainder x a b c)

/-- Evaluation of the coordinate polynomials commutes with substitution. -/
theorem transform_aeval (x : ι × Fin 4 → A) (m a b c : F) :
    (fun j ↦ aeval x (transform (X (R := F)) m a b c j)) = transform x m a b c := by
  funext j
  cases j <;> simp only [transform, Sum.elim_inl, Sum.elim_inr, quadraticValue, remainder,
    map_add, map_mul, map_sub, map_pow, AlgHom.commutes, aeval_X]

/-- Arbitrary target coordinates lift through the substitution, with no
distinctness requirement among the three roots. -/
theorem transform_surjective {m a b c : F} (ha : m ≠ a) (hb : m ≠ b) (hc : m ≠ c) :
    Function.Surjective (fun x : ι × Fin 4 → A ↦ transform x m a b c) := by
  intro y
  let d := (m - a) * (m - b) * (m - c)
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))
    (sub_ne_zero.mpr hc)
  let r : ι × Fin 3 → A := fun j ↦ y (.inr j)
  let s : ι → A := fun i ↦ algebraMap F A d⁻¹ * (y (.inl i) - quadraticValue r m i)
  let x : ι × Fin 4 → A := fun j ↦
    Fin.snoc (α := fun _ ↦ A)
      (fun k : Fin 3 ↦ r (j.1, k) + algebraMap F A (rootCoefficients a b c k) * s j.1)
      (s j.1) j.2
  have hx (i : ι) : x (i, 3) = s i := Fin.snoc_last _ _
  have hr : remainder x a b c = r := by
    funext j
    rw [remainder, hx]
    change Fin.snoc (α := fun _ ↦ A)
      (fun k : Fin 3 ↦ r (j.1, k) + algebraMap F A (rootCoefficients a b c k) * s j.1)
      (s j.1) j.2.castSucc - _ = r j
    rw [Fin.snoc_castSucc, add_sub_cancel_right]
  refine ⟨x, ?_⟩
  funext j
  cases j with
  | inr j =>
    change remainder x a b c j = _
    rw [hr]
  | inl i =>
    change quadraticValue (remainder x a b c) m i + algebraMap F A d * x (i, 3) = _
    rw [hr, hx]
    dsimp only [s]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hd, map_one, one_mul, add_sub_cancel]

end HilbertianFields.Diamond.Coordinates
