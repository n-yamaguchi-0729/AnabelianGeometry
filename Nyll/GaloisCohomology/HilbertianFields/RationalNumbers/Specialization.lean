/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Hilbertian
public import Mathlib.RingTheory.Int.Basic

/-!
# The no-root form of Hilbert irreducibility over the rationals

The usual absolute value on the integers gives integral points outside
any prescribed proper hypersurface.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {ι : Type} [Finite ι]

/-- The natural-valued absolute value on the integers. -/
def integerAbsoluteValue : AbsoluteValue ℤ ℕ where
  toFun := Int.natAbs
  map_mul' := Int.natAbs_mul
  nonneg' _ := Nat.zero_le _
  eq_zero' _ := Int.natAbs_eq_zero
  add_le' := Int.natAbs_add_le

/-- A separable polynomial without a generic rational function root retains
the absence of rational roots at an integral parameter value off any
prescribed proper hypersurface. -/
theorem exists_int_eval_no_root_rat (p : Polynomial (MvPolynomial ι ℚ))
    (q : MvPolynomial ι ℚ) (hq : q ≠ 0)
    (hs : (p.map (algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)))).Separable)
    (h : ∀ x : FractionRing (MvPolynomial ι ℚ), Polynomial.aeval x p ≠ 0) :
    ∃ n : ι → ℤ, MvPolynomial.eval (fun i ↦ (n i : ℚ)) q ≠ 0 ∧
      ∀ b : ℚ, Polynomial.eval₂ (MvPolynomial.eval fun i ↦ (n i : ℚ)) b p ≠ 0 :=
  exists_integral_eval_no_root integerAbsoluteValue ⟨2, by decide⟩ p q hq hs h

/-- **Hilbert irreducibility over the rationals, no-root form.** A separable
polynomial without a rational function root has a rational specialization
without a rational root, avoiding any prescribed proper hypersurface. -/
theorem exists_eval_no_root_rat (p : Polynomial (MvPolynomial ι ℚ))
    (q : MvPolynomial ι ℚ) (hq : q ≠ 0)
    (hs : (p.map (algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)))).Separable)
    (h : ∀ x : FractionRing (MvPolynomial ι ℚ), Polynomial.aeval x p ≠ 0) :
    ∃ a : ι → ℚ, MvPolynomial.eval a q ≠ 0 ∧
      ∀ b : ℚ, Polynomial.eval₂ (MvPolynomial.eval a) b p ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_int_eval_no_root_rat p q hq hs h
  exact ⟨fun i ↦ (n i : ℚ), hn⟩

/-- Every separable Hilbert set over the rationals contains an integer point. -/
theorem exists_int_mem_hilbertSet_rat (s : Finset (Polynomial (MvPolynomial ι ℚ)))
    (q : MvPolynomial ι ℚ) (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι ℚ)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι ℚ)))).Separable) :
    ∃ a : ι → ℤ, (fun i ↦ (a i : ℚ)) ∈ hilbertSet s q :=
  exists_integral_mem_hilbertSet integerAbsoluteValue ⟨2, by decide⟩ s q hq hs

end HilbertianFields
