/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Modulus.Modulus
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Places.Evaluation.HasValueIffMemEqOrOrdSubPos
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Point separation by a nontrivial modulus

A function with at most one simple pole cannot take the value one at two
distinct geometric places unless it is identically one. Indeed, subtracting
one would produce a principal divisor with two zeros and at most one simple
pole, contrary to degree zero.

Consequently two geometric points cannot differ by the divisor of a function
congruent to one at a modulus supported on at least two places. This applies
in particular to the reduced boundary of a curve with at least three geometric
punctures. No genus computation, Lang cover or generalized Jacobian is used.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place.CongruentOne

/-- Positive modulus congruence gives the actual residue value one. -/
theorem hasValue_one_of_pos {v : Place K F} {n : ℕ} {f : F}
    (hf : v.CongruentOne n f) (hn : 0 < n) : v.HasValue f 1 := by
  have hfOne : v.CongruentOne 1 f := hf.mono (Nat.succ_le_of_lt hn)
  obtain ⟨u, rfl, hu⟩ := hfOne
  rw [pow_one] at hu
  refine ⟨(u : v.toValuationSubring).property, ?_⟩
  change IsLocalRing.residue v.toValuationSubring (u : v.toValuationSubring) =
    algebraMap K v.ResidueField 1
  rw [map_one]
  have hz := (IsLocalRing.residue_eq_zero_iff ((u : v.toValuationSubring) - 1)).mpr hu
  rw [map_sub, map_one, sub_eq_zero] at hz
  exact hz

end Place.CongruentOne

variable [IsCurveOver K F]

/-- A function with at most one simple pole cannot take the value one on a
finite set of places whose total residue degree exceeds the pole degree.
The places and their residue degrees are those over the original base field. -/
theorem eq_one_of_single_pole_bound_of_values_degree
    (q : Place K F) (S : Finset (Place K F))
    (hdegree : (q.deg : ℤ) < ∑ v ∈ S, (v.deg : ℤ)) {f : F}
    (hbound : ∀ v : Place K F, -(Finsupp.single q 1 : Divisor K F) v ≤ v.ord f)
    (hvalue : ∀ v ∈ S, v.HasValue f 1) : f = 1 := by
  classical
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hdegree
    have hq : (0 : ℤ) ≤ q.deg := Int.natCast_nonneg _
    omega
  obtain ⟨r, hr⟩ := hS
  by_contra hf
  have hf0 : f ≠ 0 := (hvalue r hr).ne_zero one_ne_zero
  have hsub : f - 1 ≠ 0 := sub_ne_zero.mpr hf
  obtain ⟨E, hE, hdegreeE⟩ :=
    HasPrincipalDivisors.exists_divisor (K := K) (f - 1) hsub
  have hpositive (v : Place K F) (hv : v ∈ S) : 0 < E v := by
    have h := ((v.hasValue_iff_mem_and_eq_or_ord_sub_pos f 1).mp (hvalue v hv)).2
    rw [map_one] at h
    rw [hE v]
    exact h.resolve_left hf
  have hpoint : 0 ≤ (Finsupp.single q 1 : Divisor K F) :=
    Finsupp.single_nonneg.mpr zero_le_one
  have hboundSub (v : Place K F) :
      -(Finsupp.single q 1 : Divisor K F) v ≤ E v := by
    rw [hE v]
    have hnegOne : v.ord (-(1 : F)) = 0 := by
      simpa only [map_neg, map_one] using v.ord_algebraMap (-(1 : K))
    have hsum : f + -(1 : F) ≠ 0 := by
      simpa only [sub_eq_add_neg] using hsub
    have hmin := v.min_ord_le_ord_add hf0 (neg_ne_zero.mpr one_ne_zero) hsum
    have hminSub : min (v.ord f) 0 ≤ v.ord (f - 1) := by
      simpa only [hnegOne, sub_eq_add_neg] using hmin
    exact (le_min (hbound v) (neg_nonpos.mpr (hpoint v))).trans hminSub
  let B : Divisor K F := ∑ v ∈ S, Finsupp.single v 1
  have hB (v : Place K F) : B v = if v ∈ S then 1 else 0 := by
    simp only [B, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']
  have heffective : ∀ v : Place K F,
      0 ≤ (E - B + Finsupp.single q 1 : Divisor K F) v := by
    intro v
    change 0 ≤ E v - B v + Finsupp.single q 1 v
    rw [hB v]
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv]
      have hpos := hpositive v hv
      have hq : 0 ≤ (Finsupp.single q 1 : Divisor K F) v := hpoint v
      omega
    · rw [ite_eq_right hv]
      have hlow := hboundSub v
      omega
  have hnonneg := Divisor.degree_nonneg_of_nonneg heffective
  have hdegreeB : Divisor.degree B = ∑ v ∈ S, (v.deg : ℤ) := by
    simp only [B, map_sum, Divisor.degree_single, one_mul]
  rw [map_add, map_sub, hdegreeE, hdegreeB, Divisor.degree_single, one_mul] at hnonneg
  omega

variable [IsAlgClosed K]

/-- A function with at most one simple pole is determined by its common value
one at two distinct geometric places. -/
theorem eq_one_of_single_pole_bound_of_two_values
    (q r s : Place K F) (hrs : r ≠ s) {f : F}
    (hbound : ∀ v : Place K F, -(Finsupp.single q 1 : Divisor K F) v ≤ v.ord f)
    (hr : r.HasValue f 1) (hs : s.HasValue f 1) : f = 1 := by
  classical
  refine eq_one_of_single_pole_bound_of_values_degree q {r, s} ?_ hbound ?_
  · simp only [Finset.sum_pair hrs, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one]
    omega
  · intro v hv
    rcases (show v = r ∨ v = s by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hv) with h | h
    · subst v
      exact hr
    · subst v
      exact hs

namespace Modulus

/-- Congruence at two boundary places separates two actual geometric point
divisors. Higher modulus multiplicities are allowed as well. -/
theorem eq_of_single_sub_single_congruentOne
    (D : Modulus K F) (hD : 1 < D.support.card)
    (p q : Place K F) {f : F} (hf : D.CongruentOne f)
    (hdiv : ∀ v : Place K F,
      (Finsupp.single p 1 - Finsupp.single q 1 : Divisor K F) v = v.ord f) :
    p = q := by
  classical
  obtain ⟨r, hr, s, hs, hrs⟩ := Finset.one_lt_card.mp hD
  have hrD : D r ≠ 0 := Finsupp.mem_support_iff.mp hr
  have hsD : D s ≠ 0 := Finsupp.mem_support_iff.mp hs
  have hpoint : 0 ≤ (Finsupp.single p 1 : Divisor K F) :=
    Finsupp.single_nonneg.mpr zero_le_one
  have hbound (v : Place K F) :
      -(Finsupp.single q 1 : Divisor K F) v ≤ v.ord f := by
    rw [← hdiv v]
    change -Finsupp.single q 1 v ≤ Finsupp.single p 1 v - Finsupp.single q 1 v
    have hv : 0 ≤ (Finsupp.single p 1 : Divisor K F) v := hpoint v
    omega
  have hfOne : f = 1 :=
    eq_one_of_single_pole_bound_of_two_values q r s hrs hbound
      ((hf.2 r hrD).hasValue_one_of_pos (Nat.pos_of_ne_zero hrD))
      ((hf.2 s hsD).hasValue_one_of_pos (Nat.pos_of_ne_zero hsD))
  by_contra hpq
  have hp := hdiv p
  rw [Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hpq, hfOne, Place.ord_one] at hp
  omega

end Modulus

end AlgebraicCurve
