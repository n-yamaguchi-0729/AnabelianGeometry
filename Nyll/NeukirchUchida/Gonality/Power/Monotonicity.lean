/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Power.RootHeight
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.MinpolyEvaluation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Gonality descends along finite extensions, including inseparable extensions -/

public section

universe u

open AlgebraicCurve IntermediateField Module

namespace Nyll.NeukirchUchida.Gonality

variable {k : Type u} {E R : Type*} [Field k] [IsAlgClosed k] [Field E] [Field R]
    [Algebra k E] [Algebra k R] [Algebra E R] [IsScalarTower k E R] [FiniteDimensional E R]

/-- On a subfield of a function field over algebraically closed constants,
there is a coordinate of degree no greater than any prescribed coordinate
degree upstairs. A specialization of the minimal polynomial gives the
coordinate, with inseparable multiplicities accounted for by its degree. -/
theorem exists_coordinate_of_finite_extension {s : E} (hs : Transcendental k s)
    [FiniteDimensional k⟮s⟯ E] {z : R} (hz : Transcendental k z)
    [FiniteDimensional k⟮z⟯ R] :
    ∃ x : E, Transcendental k x ∧ FiniteDimensional k⟮x⟯ E ∧
      finrank k⟮x⟯ E ≤ finrank k⟮z⟯ R := by
  have hi := Algebra.IsIntegral.isIntegral (R := E) z
  obtain ⟨c, hc⟩ := exists_transcendental_eval hz (minpoly.ne_zero hi) (minpoly.aeval E z)
  let x := (minpoly E z).eval (algebraMap k E c)
  have hf : FiniteDimensional k⟮x⟯ E := finiteDimensional_adjoin_of_transcendental s hc
  let A := AlgebraicClosure E
  let M := normalClosure E R A
  have : Nonempty (R →ₐ[E] A) := ⟨IsAlgClosed.lift⟩
  have ht := (transcendental_algebraMap_iff (algebraMap E M).injective).mpr hs
  have hm : FiniteDimensional k⟮algebraMap E M s⟯ M := finite_coordinate
  have := isCurveOver_of_transcendental_of_perfectField ht hm
  have := essFiniteType_of_finiteDimensional_adjoin_simple hm
  obtain ⟨a₀, h₀, d₀, s₀⟩ := exists_separating_transcendental_of_perfectField ht hm
  have := nonempty_place_of_transcendental_of_finiteDimensional k _ h₀ d₀
  have := finiteDimensional_lSpace_zero k M
  have h := height_minpoly_eval (E := E) (M := M) hz c
  rw [height_map hc, Nat.cast_mul] at h
  refine ⟨x, hc, hf, ?_⟩
  have hp : (0 : ℤ) < finrank E M := Nat.cast_pos.mpr finrank_pos
  exact_mod_cast (mul_le_mul_iff_of_pos_right hp).mp h

end Nyll.NeukirchUchida.Gonality
