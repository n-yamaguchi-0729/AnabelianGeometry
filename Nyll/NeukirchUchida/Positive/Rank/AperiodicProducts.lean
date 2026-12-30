/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.AperiodicResidue
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.ProjectiveProducts
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # Detecting a nonconstant factor by a finite set of translations -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField AlgebraicCurve

variable {E Ω J : Type*} [Field E] [Field Ω] {p : ℕ} [Fact p.Prime]

/-- One nonconstant factor forces a nonconstant translated product.
The number of candidate translations need only exceed the number
of factors, even when some factors agree. -/
theorem exists_aperiodic_product [Algebra (ZMod p) Ω] [Algebra.IsAlgebraic (ZMod p) Ω]
    [IsAlgClosed Ω] (e : Ω →+* E) (s : Finset J) (y : J → E) (t : Finset Ω)
    (ht : s.card < t.card) {q : J} (hq : q ∈ s) (hy : Aperiodic p (y q)) :
    ∃ b ∈ t, Aperiodic p (∏ r ∈ s, (y r - e b)) := by
  let _ := e.toAlgebra
  let _ : Algebra (ZMod p) E := (e.comp (algebraMap (ZMod p) Ω)).toAlgebra
  have tower := IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := Ω) (A := E) fun _ ↦ rfl
  by_contra! h
  apply hy.transcendental (ZMod p)
  suffices ha : IsAlgebraic Ω (y q) from ha.restrictScalars (ZMod p)
  refine isAlgebraic_of_constant_products s y t ht (fun b hb ↦ ?_) hq
  have he : (∏ r ∈ s, (algebraMap Ω E b - y r)) =
      (-1) ^ s.card * ∏ r ∈ s, (y r - e b) := by
    rw [← Finset.prod_neg]
    exact Finset.prod_congr rfl fun r _ ↦ (neg_sub _ _).symm
  rw [he]
  have hp := (not_aperiodic_iff (ZMod p)).mp (h b hb)
  have hn : IsAlgebraic Ω ((-1 : E) ^ s.card) := (isAlgebraic_one.neg).pow _
  have hm := mem_algebraicClosure_iff.mpr (hn.mul (hp.tower_top Ω))
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure Ω E)] at hm
  exact mem_bot.mp hm

/-- A nonconstant denominator with a nonzero numerator forces the
numerator to be nonconstant if their power ratio is algebraic. -/
theorem Aperiodic.of_power_ratio [Algebra (ZMod p) E] {x y : E} {m n : ℕ}
    (hy : Aperiodic p y) (hx : x ≠ 0) (hn : 0 < n)
    (h : IsAlgebraic (ZMod p) (x ^ m / y ^ n)) : Aperiodic p x := by
  by_contra hx'
  have ht := (not_aperiodic_iff (ZMod p)).mp hx'
  have ha := (ht.pow m).mul h.inv
  rw [← div_eq_mul_inv, div_div_cancel₀ (pow_ne_zero _ hx)] at ha
  exact (hy.transcendental (ZMod p)).pow hn ha

/-- A finite set of translates detects nontrivial support of any
family of projected numerators. Both exponents may depend on the
translate. -/
theorem exists_aperiodic_projection [Algebra (ZMod p) Ω] [Algebra.IsAlgebraic (ZMod p) Ω]
    [IsAlgClosed Ω] [Algebra (ZMod p) E] (e : Ω →+* E) (s : Finset J)
    (y : J → E) (t : Finset Ω) (ht : s.card < t.card)
    {q : J} (hq : q ∈ s) (hy : Aperiodic p (y q))
    (a : Ω → E) (ha : ∀ b ∈ t, a b ≠ 0)
    (h : ∀ b ∈ t, ∃ m n : ℕ, n ≠ 0 ∧ IsAlgebraic (ZMod p)
      (a b ^ m / (∏ r ∈ s, (y r - e b)) ^ n)) :
    ∃ b ∈ t, Aperiodic p (a b) := by
  obtain ⟨b, hb, hp⟩ := exists_aperiodic_product e s y t ht hq hy
  obtain ⟨m, n, hn, hm⟩ := h b hb
  exact ⟨b, hb, hp.of_power_ratio (ha b hb) (Nat.pos_of_ne_zero hn) hm⟩

end Nyll.NeukirchUchida.Positive
