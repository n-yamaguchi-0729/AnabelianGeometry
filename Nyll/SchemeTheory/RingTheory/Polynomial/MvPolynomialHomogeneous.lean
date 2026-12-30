/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.Choose

/-! # Homogeneity and evaluation at integral points -/

@[expose] public section

namespace MvPolynomial

/-- Integer points determine a polynomial over a characteristic-zero domain. -/
theorem ext_of_eval_intCast_eq {R ι : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p q : MvPolynomial ι R}
    (h : ∀ c : ι → ℤ, eval (fun i => (c i : R)) p = eval (fun i => (c i : R)) q) : p = q := by
  classical
  obtain ⟨s, P, hP⟩ := exists_finset_rename (p - q)
  suffices P = 0 by
    rw [← sub_eq_zero, hP, this, map_zero]
  let grid := (Finset.range (P.totalDegree + 1)).image (Nat.cast : ℕ → R)
  apply eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ grid)
  · intro i
    rw [show grid.card = P.totalDegree + 1 by
      dsimp only [grid]
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]]
    exact (degreeOf_le_totalDegree P i).trans_lt (Nat.lt_succ_self _)
  · intro x hx
    choose n hn using fun i ↦ (Finset.mem_image.mp (hx i)).imp fun _ hm ↦ hm.2
    let c : ι → ℤ := Function.extend ((↑) : s → ι) (fun i ↦ (n i : ℤ)) (fun _ ↦ 0)
    have hc : (fun i : s ↦ (c i : R)) = x := by
      funext i
      change ((Function.extend ((↑) : s → ι) (fun k ↦ (n k : ℤ)) (fun _ ↦ 0) i : ℤ) : R) = x i
      rw [Subtype.val_injective.extend_apply, Int.cast_natCast]
      exact hn i
    rw [← hc, ← show eval (fun i ↦ (c i : R)) (rename ((↑) : s → ι) P) =
        eval (fun i : s ↦ (c i : R)) P from eval_rename _ _ _, ← hP, map_sub, h, sub_self]

/-- Scaling by two detects the degree of every nonzero monomial coefficient. -/
theorem isHomogeneous_of_eval_double
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {ι : Type*} (P : MvPolynomial ι R) (d : ℕ)
    (h : ∀ c : ι → ℤ, eval (fun i => ((2 * c i : ℤ) : R)) P =
      (2 : R) ^ d * eval (fun i => (c i : R)) P) :
    P.IsHomogeneous d := by
  classical
  let scale : MvPolynomial ι R →ₐ[R] MvPolynomial ι R := aeval ((2 : R) • X)
  have hscale : scale P = (2 : R) ^ d • P := by
    apply ext_of_eval_intCast_eq
    intro c
    change aeval (fun i => (c i : R)) (scale P) =
      aeval (fun i => (c i : R)) ((2 : R) ^ d • P)
    dsimp only [scale]
    rw [comp_aeval_apply]
    simp only [Pi.smul_apply, map_smul, aeval_X, smul_eq_mul]
    simpa only [aeval_eq_eval, Int.cast_mul, Int.cast_ofNat] using h c
  have hsum : scale P = ∑ m ∈ P.support, (2 : R) ^ m.degree • monomial m (P.coeff m) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : (monomial m (P.coeff m)).IsHomogeneous m.degree :=
      isHomogeneous_monomial _ rfl
    simpa only [scale, aeval_X_left_apply] using
      hm.aeval_smul (2 : R) (X : ι → MvPolynomial ι R)
  intro m hm
  have hcoeff : (scale P).coeff m = (2 : R) ^ m.degree * P.coeff m := by
    rw [hsum, coeff_sum, Finset.sum_eq_single m]
    · rw [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial, ite_eq_left rfl, smul_eq_mul]
    · intro j _ hj
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial, ite_eq_right hj.symm, smul_zero]
    · exact fun hnot ↦ (hnot (mem_support_iff.mpr hm)).elim
  have heq := congrArg (fun p : MvPolynomial ι R ↦ p.coeff m) hscale
  rw [hcoeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at heq
  have hpow : (2 : ℕ) ^ m.degree = 2 ^ d := by
    apply Nat.cast_injective (R := R)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using mul_right_cancel₀ hm heq
  change Finsupp.weight (fun _ : ι ↦ 1) m = d
  rw [← Finsupp.degree_eq_weight_one]
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow

/-- Scaling by integers detects the degree of every nonzero monomial coefficient. -/
theorem isHomogeneous_of_forall_eval_intCast_mul_eq_pow_mul
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {ι : Type*} (P : MvPolynomial ι R) (d : ℕ)
    (h : ∀ (n : ℤ) (c : ι → ℤ), eval (fun i => ((n * c i : ℤ) : R)) P =
      (n : R) ^ d * eval (fun i => (c i : R)) P) :
    P.IsHomogeneous d :=
  isHomogeneous_of_eval_double P d fun c => by
    simpa only [Int.cast_ofNat] using h 2 c

/-- Multiplication by a homogeneous polynomial shifts homogeneous components by its degree. -/
theorem homogeneousComponent_mul_of_isHomogeneous_right {σ R : Type*}
    [CommSemiring R] {g : MvPolynomial σ R} {m : ℕ} (hg : g.IsHomogeneous m)
    (f : MvPolynomial σ R) (d : ℕ) :
    MvPolynomial.homogeneousComponent (m + d) (f * g) =
      MvPolynomial.homogeneousComponent d f * g := by
  simpa only [MvPolynomial.homogeneousComponent, Nat.add_sub_cancel_left] using
    MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (w := (1 : σ → ℕ)) (f := f) hg (Nat.le_add_right m d)

/-- A nonzero polynomial over an infinite integral domain has a nonzero value. -/
theorem exists_eval_ne_zero_of_ne_zero {σ R : Type*} [CommRing R] [IsDomain R]
    [Infinite R] {p : MvPolynomial σ R} (hp : p ≠ 0) : ∃ a : σ → R, MvPolynomial.eval a p ≠ 0 := by
  have h := (not_congr (MvPolynomial.funext_iff (p := p) (q := 0))).mp hp
  simpa only [map_zero] using not_forall.mp h

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The homogeneous components of an element of a homogeneously generated ideal stay in it. -/
theorem homogeneousComponent_mem_span {σ R : Type*} [CommSemiring R]
    (s : Set (MvPolynomial σ R)) (hs : ∀ p ∈ s, ∃ d : ℕ, p.IsHomogeneous d) :
    ∀ p ∈ Ideal.span s, ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ Ideal.span s :=
  fun _ hp d ↦ MvPolynomial.homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule σ R) s hs) hp d

end MvPolynomial
