/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Ultrapower

/-!
# Polynomial representatives in an ultrapower

We use two levels of polynomials, first over a field and then over its
polynomial ring. For the second level the bound on the coefficients
records their degrees in the first variable.
-/

@[expose] public section

namespace HilbertianFields.FunctionFields

open Filter Polynomial

variable {I A R L : Type*} [CommRing A] [Nontrivial A] [CommRing R] [Field L]
  {D : Ultrafilter I}

/-- Coefficient representatives of bounded size give polynomial representatives
of bounded degree and coefficient size. They compute evaluations pointwise. -/
theorem bounded_polynomial_representatives
    (ρ : R →+* Germ D.toFilter L) (f : A →+* L)
    (size : A → ℕ) (h0 : size 0 = 0)
    (hadd : ∀ a b, size (a + b) ≤ max (size a) (size b))
    (hc : ∀ c : R, ∃ g : I → A, ∃ m : ℕ, (∀ i, size (g i) ≤ m) ∧
      ρ c = Germ.coeRingHom D.toFilter (fun i ↦ f (g i)))
    (p : Polynomial R) :
    ∃ q : I → Polynomial A, ∃ n m : ℕ, (∀ i, (q i).natDegree ≤ n) ∧
      (∀ i j, size ((q i).coeff j) ≤ m) ∧
      (∀ j, ρ (p.coeff j) = Germ.coeRingHom D.toFilter (fun i ↦ f ((q i).coeff j))) ∧
      ∀ z : I → L, eval₂ ρ (Germ.coeRingHom D.toFilter z) p =
        Germ.coeRingHom D.toFilter (fun i ↦ eval₂ f (z i) (q i)) := by
  induction p using Polynomial.induction_on with
  | C c =>
    obtain ⟨g, m, hg, he⟩ := hc c
    refine ⟨fun i ↦ C (g i), 0, m, fun _ ↦ (natDegree_C _).le, ?_, ?_, ?_⟩
    · intro i j
      by_cases hj : j = 0
      · rw [hj, coeff_C_zero]
        exact hg i
      · rw [coeff_C_of_ne_zero hj, h0]
        exact Nat.zero_le _
    · intro j
      by_cases hj : j = 0
      · simpa only [hj, coeff_C_zero] using he
      · simp only [coeff_C_of_ne_zero hj, map_zero]
        rfl
    · intro z
      simpa only [eval₂_C] using he
  | add p r hp hr =>
    obtain ⟨q, n, m, hq, hs, he, hv⟩ := hp
    obtain ⟨q', n', m', hq', hs', he', hv'⟩ := hr
    refine ⟨fun i ↦ q i + q' i, max n n', max m m', ?_, ?_, ?_, ?_⟩
    · intro i
      exact (natDegree_add_le _ _).trans (max_le_max (hq i) (hq' i))
    · intro i j
      rw [coeff_add]
      exact (hadd _ _).trans (max_le_max (hs i j) (hs' i j))
    · intro j
      simp only [coeff_add, map_add, he, he']
      rfl
    · intro z
      simp only [eval₂_add, hv, hv']
      rfl
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    obtain ⟨q, d, m, hq, hs, he, hv⟩ := ih
    refine ⟨fun i ↦ q i * X, d + 1, m, ?_, ?_, ?_, ?_⟩
    · intro i
      exact natDegree_mul_le.trans (Nat.add_le_add (hq i) natDegree_X.le)
    · intro i j
      cases j with
      | zero =>
        rw [coeff_mul_X_zero, h0]
        exact Nat.zero_le _
      | succ j =>
        rw [coeff_mul_X]
        exact hs i j
    · intro j
      cases j with
      | zero =>
        simp only [coeff_mul_X_zero, map_zero]
        rfl
      | succ j =>
        simpa only [coeff_mul_X] using he j
    · intro z
      simp only [eval₂_mul_X, hv]
      rfl

end HilbertianFields.FunctionFields
