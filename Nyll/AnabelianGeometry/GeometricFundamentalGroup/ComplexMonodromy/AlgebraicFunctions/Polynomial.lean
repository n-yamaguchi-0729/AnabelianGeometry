/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.AlgebraicFunctions.Descent
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.AlgebraicFunctions.Growth
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.AlgebraicFunctions.ImplicitDerivative
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.AlgebraicFunctions.Removable
public import Mathlib.Analysis.Complex.Liouville

/-!
# Continuous integral functions on a punctured complex line

A global continuous branch of a monic algebraic equation outside a
finite set comes from a polynomial. The equation need not be separable:
we first pass to a generically simple equation for the same branch.
Integrality bounds its growth, so the finitely many singularities are
removable and Liouville's theorem applies. When the coefficient field
is algebraically closed, the polynomial descends to that field.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Filter Polynomial

variable {K : Type*} [Field K]

/-- A continuous branch of a monic equation on a cofinite open subset
of the complex line is a polynomial of explicitly bounded degree. -/
theorem exists_complex_polynomial_of_continuous_integral [Algebra K ℂ] {s : Set ℂ}
    (hs : s.Finite) (g : ℂ → ℂ) (hc : ContinuousOn g sᶜ)
    {P : K[X][X]} (hm : P.Monic)
    (hp : ∀ z ∈ sᶜ, P.eval₂ (aeval z : K[X] →ₐ[K] ℂ).toRingHom (g z) = 0) :
    ∃ p : ℂ[X], p.natDegree ≤ rootGrowthDegree P ∧ ∀ z ∈ sᶜ, g z = eval z p := by
  have hd := eventually_differentiableAt_of_continuous_integral hs hc hm hp
  have hb : ∀ᶠ z in cofinite, ‖g z‖ ≤ rootMajorant P z := by
    filter_upwards [hs.compl_mem_cofinite] with z hz
    exact norm_le_rootMajorant hm (hp z hz)
  obtain ⟨f, hf, hfg⟩ := exists_entire_of_eventually_differentiableAt hd
    (continuous_rootMajorant P) hb
  have he (z : ℂ) (hz : z ∈ sᶜ) : f z = g z :=
    hfg z (hc.continuousAt (hs.isClosed.isOpen_compl.mem_nhds hz))
  have hpf : ∀ᶠ z in cofinite, P.eval₂ (aeval z : K[X] →ₐ[K] ℂ).toRingHom (f z) = 0 := by
    filter_upwards [hs.compl_mem_cofinite] with z hz
    rw [he z hz, hp z hz]
  obtain ⟨p, hdeg, hfp⟩ := hf.exists_eq_polynomial_eval_of_isBigO_pow
    (isBigO_pow_of_eventually_integral hm hpf)
  exact ⟨p, hdeg, fun z hz ↦ (he z hz).symm.trans (congrFun hfp z)⟩

/-- Over an algebraically closed coefficient field the polynomial
representative descends, with the same explicit degree bound. -/
theorem exists_polynomial_of_continuous_integral_with_degree
    [IsAlgClosed K] [Algebra K ℂ] {s : Set ℂ}
    (hs : s.Finite) (g : ℂ → ℂ) (hc : ContinuousOn g sᶜ)
    {P : K[X][X]} (hm : P.Monic)
    (hp : ∀ z ∈ sᶜ, P.eval₂ (aeval z : K[X] →ₐ[K] ℂ).toRingHom (g z) = 0) :
    ∃ q : K[X], q.natDegree ≤ rootGrowthDegree P ∧ ∀ z ∈ sᶜ, g z = aeval z q := by
  have : CharZero K := (algebraMap K ℂ).charZero
  obtain ⟨p, hdeg, he⟩ := exists_complex_polynomial_of_continuous_integral hs g hc hm hp
  have ht : ((algebraMap K ℂ) ⁻¹' s)ᶜ.Infinite :=
    (hs.preimage (algebraMap K ℂ).injective.injOn).infinite_compl
  have hv : ∀ a ∈ ((algebraMap K ℂ) ⁻¹' s)ᶜ, eval (algebraMap K ℂ a) p ∈
      (algebraMap K ℂ).range := by
    intro a ha
    rw [← he _ ha]
    exact mem_range_of_integral_at_algebraMap hm a (hp _ ha)
  obtain ⟨q, rfl⟩ := exists_polynomial_of_values_mem_range p ht hv
  rw [natDegree_map_eq_of_injective (algebraMap K ℂ).injective] at hdeg
  exact ⟨q, hdeg, fun z hz ↦ (he z hz).trans (eval_map_algebraMap q z)⟩

/-- A continuous integral algebraic function on the complement of
finitely many complex points is polynomial over its algebraically
closed coefficient field. -/
theorem exists_polynomial_of_continuous_integral [IsAlgClosed K] [Algebra K ℂ] {s : Set ℂ}
    (hs : s.Finite) (g : ℂ → ℂ) (hc : ContinuousOn g sᶜ)
    {P : K[X][X]} (hm : P.Monic)
    (hp : ∀ z ∈ sᶜ, P.eval₂ (aeval z : K[X] →ₐ[K] ℂ).toRingHom (g z) = 0) :
    ∃ q : K[X], ∀ z ∈ sᶜ, g z = aeval z q := by
  obtain ⟨q, -, hq⟩ := exists_polynomial_of_continuous_integral_with_degree hs g hc hm hp
  exact ⟨q, hq⟩

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
