/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Algebraic.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.ProjectiveInterpolation

/-! # Products with scalar or projective specializations -/

public section

universe u

open Polynomial

namespace AlgebraicCurve

variable {K : Type u} {E ι : Type*} [Field K] [Field E] [Algebra K E]
    (s : Finset ι) (z : ι → E)

private theorem product_degree :
    (∏ i ∈ s, (X - C (z i))).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp only [natDegree_sub_C, natDegree_X, Finset.sum_const, smul_eq_mul, mul_one]

/-- More scalar values than the number of factors suffice to force
every root to be algebraic. The interpolation nodes can lie in a
finite field and the roots need not be distinct. -/
theorem isAlgebraic_of_constant_products (t : Finset K) (ht : s.card < t.card)
    (h : ∀ c ∈ t, (∏ i ∈ s, (algebraMap K E c - z i)) ∈ Set.range (algebraMap K E))
    {i : ι} (hi : i ∈ s) : IsAlgebraic K (z i) := by
  let P := ∏ i ∈ s, (X - C (z i))
  have hp : P.Monic := monic_prod_X_sub_C z s
  have hd : P.natDegree < t.card := (product_degree s z).trans_lt ht
  obtain ⟨Q, hQ⟩ := Polynomial.eq_map_of_constant_values t hd (fun c hc ↦ by
    simpa only [P, eval_prod, eval_sub, eval_X, eval_C] using h c hc)
  refine ⟨Q, fun he ↦ hp.ne_zero (by rw [← hQ, he, Polynomial.map_zero]), ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, hQ]
  dsimp only [P]
  rw [eval_prod]
  exact Finset.prod_eq_zero hi (by rw [eval_sub, eval_X, eval_C, sub_self])

variable (σ : E ≃ₐ[K] E) (t : Finset K) (ht : 2 * s.card < t.card)
    (h : ∀ c ∈ t, σ (∏ i ∈ s, (algebraMap K E c - z i)) /
      (∏ i ∈ s, (algebraMap K E c - z i)) ∈ Set.range (algebraMap K E))

include ht h in
/-- A quotient of conjugate products in the scalar field at more
than twice the number of factors determines a polynomial identity.
No algebraic closedness, infinitude or nonvanishing at the nodes is
required. -/
theorem projective_product_identity (f : E →ₗ[K] K) :
    let P := ∏ i ∈ s, (X - C (z i))
    let Q := ∏ i ∈ s, (X - C (σ (z i)))
    P * (projectCoefficients f Q).map (algebraMap K E) =
      Q * (projectCoefficients f P).map (algebraMap K E) := by
  apply Polynomial.projective_interpolation f t
  · rw [product_degree s z, product_degree s (fun i ↦ σ (z i)), ← two_mul]
    exact ht
  intro c hc
  obtain ⟨u, hu⟩ := h c hc
  refine ⟨u, ?_⟩
  simp only [eval_prod, eval_sub, eval_X, eval_C, Algebra.smul_def]
  let x := ∏ i ∈ s, (algebraMap K E c - z i)
  have hx : σ x = algebraMap K E u * x := by
    by_cases he : x = 0
    · rw [he, map_zero, mul_zero]
    exact (div_eq_iff he).mp hu.symm
  simpa only [x, map_prod, map_sub, σ.commutes] using hx

include ht h in
/-- If the quotient of a conjugate product and the original is scalar
at more than twice the number of factors, the automorphism permutes
the set of roots, over an arbitrary field. -/
theorem exists_eq_of_projective_products {i : ι} (hi : i ∈ s) :
    ∃ j ∈ s, σ (z i) = z j := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  let P := ∏ i ∈ s, (X - C (z i))
  let Q := ∏ i ∈ s, (X - C (σ (z i)))
  let A := (projectCoefficients f Q).map (algebraMap K E)
  let B := (projectCoefficients f P).map (algebraMap K E)
  have hP : P.Monic := monic_prod_X_sub_C z s
  have hb : B ≠ 0 := Polynomial.map_ne_zero
    (Polynomial.Monic.projectCoefficients hf hP).ne_zero
  have he : P * A = Q * B := projective_product_identity s z σ t ht h f
  let τ : E →+* E := σ.toAlgHom.toRingHom
  have htau (R : K[X]) : (R.map (algebraMap K E)).map τ = R.map (algebraMap K E) := by
    rw [Polynomial.map_map, show τ.comp (algebraMap K E) = algebraMap K E from
      RingHom.ext fun x ↦ σ.commutes x]
  have hp : P.map τ = Q := by
    change P.map τ = ∏ i ∈ s, (X - C (τ (z i)))
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  have hv := congrArg (fun R : E[X] ↦ R.map τ) he
  rw [Polynomial.map_mul, Polynomial.map_mul, hp, show A.map τ = A from htau _,
    show B.map τ = B from htau _] at hv
  have hc : P * Q.map τ = Q * Q := by
    apply mul_right_cancel₀ hb
    rw [mul_assoc, ← hv, mul_left_comm, he, mul_assoc]
  have hz : Q.eval (σ (z i)) = 0 := by
    dsimp only [Q]
    rw [eval_prod]
    exact Finset.prod_eq_zero hi (by rw [eval_sub, eval_X, eval_C, sub_self])
  have hw := congrArg (eval (τ (σ (z i)))) hc
  rw [eval_mul, eval_mul, eval_map_apply, hz, map_zero, mul_zero] at hw
  have hh : Q.eval (σ (σ (z i))) = 0 := (mul_eq_zero.mp hw.symm).elim id id
  simp only [Q, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero] at hh
  obtain ⟨j, hj, heq⟩ := hh
  exact ⟨j, hj, σ.injective heq⟩

end AlgebraicCurve
