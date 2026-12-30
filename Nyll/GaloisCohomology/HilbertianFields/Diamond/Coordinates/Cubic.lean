/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fin.VecNotation

/-!
# Cubic coordinates for the diamond argument

In each block of four coordinates, view the block as the coefficients of
a cubic. Subtract the leading coefficient times the monic cubic with
three prescribed roots. The three coefficients of the remainder suffice
to recover the values at those roots, even when some of them coincide.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.Diamond

variable {F E A ι : Type*} [Field F] [Field E] [Algebra F E] [CommRing A] [Algebra F A]

/-- Evaluate the cubic with the four coefficients belonging to a given index. -/
def cubicValue (x : ι × Fin 4 → E) (m : F) (i : ι) : E :=
  x (i, 0) + algebraMap F E m * x (i, 1) + algebraMap F E m ^ 2 * x (i, 2) +
    algebraMap F E m ^ 3 * x (i, 3)

namespace Coordinates

/-- The lower three coefficients of the monic cubic with roots `a`, `b`, `c`. -/
def rootCoefficients (a b c : F) : Fin 3 → F :=
  ![-(a * b * c), a * b + a * c + b * c, -(a + b + c)]

/-- The remainder upon division by the monic cubic with prescribed roots. -/
def remainder (x : ι × Fin 4 → A) (a b c : F) (j : ι × Fin 3) : A :=
  x (j.1, j.2.castSucc) - algebraMap F A (rootCoefficients a b c j.2) * x (j.1, 3)

/-- Evaluation of the quadratic remainders. -/
def quadraticValue (r : ι × Fin 3 → A) (m : F) (i : ι) : A :=
  r (i, 0) + algebraMap F A m * r (i, 1) + algebraMap F A m ^ 2 * r (i, 2)

/-- Evaluation separates the remainder from the leading coefficient. -/
theorem cubicValue_eq (x : ι × Fin 4 → E) (m a b c : F) (i : ι) :
    cubicValue x m i = quadraticValue (remainder x a b c) m i +
      algebraMap F E ((m - a) * (m - b) * (m - c)) * x (i, 3) := by
  have hd : ∀ j : Fin 3, remainder x a b c (i, j) =
      x (i, j.castSucc) - algebraMap F E (rootCoefficients a b c j) * x (i, 3) :=
    fun _ ↦ rfl
  rw [quadraticValue, hd, hd, hd]
  change cubicValue x m i =
    x (i, 0) - algebraMap F E (-(a * b * c)) * x (i, 3) +
    algebraMap F E m * (x (i, 1) - algebraMap F E (a * b + a * c + b * c) * x (i, 3)) +
    algebraMap F E m ^ 2 * (x (i, 2) - algebraMap F E (-(a + b + c)) * x (i, 3)) + _
  simp only [cubicValue, map_mul, map_sub, map_add, map_neg]
  ring

end Coordinates

end HilbertianFields.Diamond
