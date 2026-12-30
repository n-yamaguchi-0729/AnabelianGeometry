/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilOpposite

/-!
# Cyclic products of evaluations

Given three sections with zero divisors D, E, H, compare their product at
P, Q, R with the product obtained by cyclically permuting P, Q, R. Taking
ratios to the third section makes this independent of all local choices.
-/

@[expose] public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A cyclic relation between the values of three members of a linear system. -/
def CyclicAt (D E H : Divisor K F) (P Q R : Place K F) : Prop :=
  ∃ (t u : F) (a b c d : K), t ≠ 0 ∧ u ≠ 0 ∧
    (∀ v, (D - H) v = v.ord t) ∧ (∀ v, (E - H) v = v.ord u) ∧
    P.HasValue t a ∧ Q.HasValue t b ∧ Q.HasValue u c ∧ R.HasValue u d ∧ a * c = b * d

variable [IsAlgClosed K] [IsCurveOver K F]

/-- Either of the two ratios may be multiplied independently by a nonzero scalar. -/
theorem cyclicAt_iff_of_values {D E H : Divisor K F} {P Q R : Place K F}
    {t u : F} {a b c d : K} (ht : t ≠ 0) (hu : u ≠ 0)
    (hd : ∀ v, (D - H) v = v.ord t) (he : ∀ v, (E - H) v = v.ord u)
    (hp : P.HasValue t a) (hq : Q.HasValue t b) (hq' : Q.HasValue u c)
    (hr : R.HasValue u d) : CyclicAt D E H P Q R ↔ a * c = b * d := by
  constructor
  · rintro ⟨t', u', a', b', c', d', ht', hu', hd', he', hp', hb', hc', hr', h⟩
    obtain ⟨s, hs, rfl⟩ := proportional_of_same_orders P ht' ht
      (fun v => (hd' v).symm.trans (hd v))
    obtain ⟨r, hrr, rfl⟩ := proportional_of_same_orders Q hu' hu
      (fun v => (he' v).symm.trans (he v))
    apply mul_left_cancel₀ (mul_ne_zero hs hrr)
    rw [mul_mul_mul_comm s r a c, mul_mul_mul_comm s r b d,
      ((P.hasValue_algebraMap s).mul hp).unique hp',
      ((Q.hasValue_algebraMap s).mul hq).unique hb',
      ((Q.hasValue_algebraMap r).mul hq').unique hc',
      ((R.hasValue_algebraMap r).mul hr).unique hr']
    exact h
  · exact fun h => ⟨t, u, a, b, c, d, ht, hu, hd, he, hp, hq, hq', hr, h⟩

end AlgebraicCurve.Divisor
