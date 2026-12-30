/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelRiemannRoch

/-!
# Opposite evaluations in a complete linear system

The ratio of two sections is specified up to a nonzero constant by
the difference of their zero divisors. Opposite values of that ratio
give a condition independent of all local trivializations.
-/

@[expose] public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The ratio of two divisors in a linear system has nonzero opposite
values at two specified points. -/
def OppositeAt (D D' : Divisor K F) (P Q : Place K F) : Prop :=
  ∃ (t : F) (c : K), t ≠ 0 ∧ c ≠ 0 ∧ (∀ v, (D - D') v = v.ord t) ∧
    P.HasValue t c ∧ Q.HasValue t (-c)

/-- Evaluate a quotient by dividing the residues when the denominator
has nonzero residue. -/
theorem quotient_value {P : Place K F} {x y : F} {a b : K}
    (hx : P.HasValue x a) (hy : P.HasValue y b) (hb : b ≠ 0) :
    P.HasValue (x / y) (a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul (hy.inv hb)

variable [IsAlgClosed K] [IsCurveOver K F]

/-- Compare functions at all places by a single nonzero scalar. -/
theorem proportional_of_same_orders (P : Place K F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ v : Place K F, v.ord x = v.ord y) :
    ∃ c : K, c ≠ 0 ∧ x = algebraMap K F c * y := by
  have hc := constantsAreBase_of_deg_eq_one P (IsCurveOver.deg_eq_one_of_isAlgClosed P)
  have hk (u : F) (_hu : u ≠ 0) (hord : ∀ v : Place K F, v.ord u = 0) :
      u ∈ (algebraMap K F).range := by
    have hu' : u ∈ LSpace (0 : Divisor K F) := by
      refine mem_lSpace_iff_ord.mpr (.inr fun v => ?_)
      rw [zero_apply, hord]
      omega
    rw [hc] at hu'
    exact hu'
  obtain ⟨c, h'⟩ := exists_constant_mul_of_orders_eq hk hx hy h
  refine ⟨c, ?_, h'⟩
  rintro rfl
  rw [map_zero, zero_mul] at h'
  exact hx h'

/-- The opposite test can be checked on any representative of the ratio. -/
theorem oppositeAt_iff_of_values {D D' : Divisor K F} {P Q : Place K F}
    {t : F} {a b : K} (ht : t ≠ 0) (hd : ∀ v, (D - D') v = v.ord t)
    (hp : P.HasValue t a) (hq : Q.HasValue t b) (ha : a ≠ 0) :
    OppositeAt D D' P Q ↔ b = -a := by
  constructor
  · rintro ⟨u, c, hu, -, hd', hp', hq'⟩
    obtain ⟨s, hs, rfl⟩ := proportional_of_same_orders P hu ht
      (fun v => (hd' v).symm.trans (hd v))
    have h₁ := ((P.hasValue_algebraMap s).mul hp).unique hp'
    have h₂ := ((Q.hasValue_algebraMap s).mul hq).unique hq'
    apply mul_left_cancel₀ hs
    rw [mul_neg, h₁, h₂]
  · rintro rfl
    exact ⟨t, a, ht, ha, hd, hp, hq⟩

end AlgebraicCurve.Divisor
