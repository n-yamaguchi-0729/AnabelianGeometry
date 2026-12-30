/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.RootTest
public import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Construction of Hilbert points

Combine the finite specialization requirements in an ultrafilter. These
requirements come from testing separable polynomials without a rational
root, with specializations constrained to a prescribed family.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {K : Type*} [Field K] {ι : Type*}

private theorem exists_ultrafilter_pair {A B X : Type*} (P : A → X → Prop) (Q : B → X → Prop)
    (h : ∀ (s : Finset A) (t : Finset B), ∃ x, (∀ a ∈ s, P a x) ∧ ∀ b ∈ t, Q b x) :
    ∃ D : Ultrafilter X, (∀ a, ∀ᶠ x in D.toFilter, P a x) ∧ ∀ b, ∀ᶠ x in D.toFilter, Q b x := by
  classical
  choose f hf using h
  let D : Ultrafilter (Finset A × Finset B) := Ultrafilter.of atTop
  refine ⟨D.map (Function.uncurry f), ?_, ?_⟩
  · intro a
    rw [Ultrafilter.coe_map, eventually_map]
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    exact (eventually_ge_atTop (({a} : Finset A), (∅ : Finset B))).mono fun st hst =>
      (hf st.1 st.2).1 a (hst.1 (Finset.mem_singleton_self a))
  · intro b
    rw [Ultrafilter.coe_map, eventually_map]
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    exact (eventually_ge_atTop ((∅ : Finset A), ({b} : Finset B))).mono fun st hst =>
      (hf st.1 st.2).2 b (hst.2 (Finset.mem_singleton_self b))

/-- Simultaneous root avoidance for monic irreducible obstructions produces
a Hilbert point. -/
theorem exists_hilbertPoint_of_finite_avoidance {I : Type*} (x : I → ι → K)
    (h : ∀ (s : Finset (FractionRing (MvPolynomial ι K))[X]) (q : MvPolynomial ι K), q ≠ 0 →
      (∀ p ∈ s, IsRootObstruction p) → ∃ a : I, MvPolynomial.eval (x a) q ≠ 0 ∧
        ∀ p ∈ s, ∀ b : K, eval₂ (MvPolynomial.eval (x a)) b
          (IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial ι K)) p) ≠ 0) :
    ∃ D : Ultrafilter I, IsHilbertPoint K (germTuple D x) := by
  classical
  let P := fun (q : {q : MvPolynomial ι K // q ≠ 0}) (a : I) => MvPolynomial.eval (x a) q.val ≠ 0
  let Q := fun (p : {p : (FractionRing (MvPolynomial ι K))[X] // IsRootObstruction p})
      (a : I) => ∀ b : K, eval₂ (MvPolynomial.eval (x a)) b
        (IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial ι K)) p.val) ≠ 0
  suffices ∃ D : Ultrafilter I, (∀ q, ∀ᶠ a in D.toFilter, P q a) ∧
      ∀ p, ∀ᶠ a in D.toFilter, Q p a by
    obtain ⟨D, hd, hd'⟩ := this
    exact ⟨D, isHilbertPoint_of_avoidance
      ((algebraicIndependent_germTuple_iff D x).mpr fun q hq => hd ⟨q, hq⟩)
      (fun p hp => hd' ⟨p, hp⟩)⟩
  apply exists_ultrafilter_pair P Q
  intro t s
  obtain ⟨a, ha, he⟩ := h (s.image Subtype.val) (∏ q ∈ t, q.val)
    (Finset.prod_ne_zero_iff.mpr fun q _ => q.property) (by
      intro p hp
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hp
      exact p.property)
  rw [map_prod, Finset.prod_ne_zero_iff] at ha
  exact ⟨a, ha, fun p hp => he p.val (Finset.mem_image_of_mem _ hp)⟩

/-- The single-equation root test supplies Hilbert points in every dimension. -/
theorem exists_hilbertPoint_of_no_root {I : Type*} (x : I → ι → K)
    (h : ∀ (p : Polynomial (MvPolynomial ι K)) (q : MvPolynomial ι K), q ≠ 0 →
      (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable →
      (∀ b : FractionRing (MvPolynomial ι K), aeval b p ≠ 0) →
      ∃ a : I, MvPolynomial.eval (x a) q ≠ 0 ∧ ∀ b : K, eval₂ (MvPolynomial.eval (x a)) b p ≠ 0) :
    ∃ D : Ultrafilter I, IsHilbertPoint K (germTuple D x) := by
  apply exists_hilbertPoint_of_finite_avoidance x
  intro s q hq hs
  have ht := obstruction_prod s hs
  obtain ⟨a, ha, hb⟩ := h _ q hq ht.1 ht.2
  refine ⟨a, ha, ?_⟩
  intro p hp b
  specialize hb b
  rw [eval₂_eq_eval_map, Polynomial.map_prod, eval_prod, Finset.prod_ne_zero_iff] at hb
  rw [eval₂_eq_eval_map]
  exact hb p hp

end HilbertianFields
