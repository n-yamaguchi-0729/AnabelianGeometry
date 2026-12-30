/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.ConstantField
public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.RationalRoot
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Localization.Integral

/-!
# Uniform bounds for algebraic elements in the ultrapower

Clear the denominators of an algebraic equation over the rational
function field of the enlarged constants. The resulting polynomial
has representatives with coefficients of uniformly bounded degree.
The rational root theorem gives the same bounds for the fractions
representing a root.
-/

@[expose] public section

namespace HilbertianFields.FunctionFields

open Filter Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {I K L : Type*} [Field K] [Field L] [Algebra K L]
  {D : Ultrafilter I} {t : L} {z : I → L}

/-- A nonzero algebraic germ satisfies an equation which can be tested
pointwise and whose coefficient degrees are bounded independently of
the index. The constant coefficient is nonzero almost everywhere. -/
theorem bounded_equation
    (hz : IsAlgebraic (adjoin (constantField K L D) {(t : Germ D.toFilter L)})
      (Germ.coeRingHom D.toFilter z))
    (hne : Germ.coeRingHom D.toFilter z ≠ 0) :
    ∃ n : ℕ, ∀ᶠ i in D.toFilter, ∃ q : Polynomial (Polynomial K),
      (∀ j, (q.coeff j).natDegree ≤ n) ∧ q.coeff 0 ≠ 0 ∧
        eval₂ (aeval (R := K) t).toRingHom (z i) q = 0 := by
  let A := Algebra.adjoin (constantField K L D) {(t : Germ D.toFilter L)}
  have ha : IsAlgebraic A (Germ.coeRingHom D.toFilter z) :=
    (IsFractionRing.isAlgebraic_iff A
      (adjoin (constantField K L D) {(t : Germ D.toFilter L)}) (Germ D.toFilter L)).mpr hz
  obtain ⟨p, hp, he⟩ := ha.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hne)
  obtain ⟨q, _, m, _, hd, hc, hv⟩ := bounded_polynomial_representatives
    (algebraMap A (Germ D.toFilter L)) (aeval (R := K) t).toRingHom
    natDegree natDegree_zero natDegree_add_le polynomial_ring_representatives p
  have h0 : ∀ᶠ i in D.toFilter, aeval t ((q i).coeff 0) ≠ 0 := by
    apply (germ_ne_zero_iff D _).mp
    exact fun h ↦ hp (Subtype.ext ((hc 0).trans h))
  have hr : ∀ᶠ i in D.toFilter, eval₂ (aeval (R := K) t).toRingHom (z i) (q i) = 0 :=
    Germ.coe_eq.mp ((hv z).symm.trans he)
  refine ⟨m, ?_⟩
  filter_upwards [h0, hr] with i hi heq
  exact ⟨q i, hd i, fun he0 ↦ hi (by rw [he0, map_zero]), heq⟩

/-- Algebraicity over the rational functions in the enlarged constants
forces a uniform bound on degrees in the original function field. -/
theorem bounded_fraction (ht : Transcendental K t) (hL : adjoin K {t} = ⊤)
    (hz : IsAlgebraic (adjoin (constantField K L D) {(t : Germ D.toFilter L)})
      (Germ.coeRingHom D.toFilter z))
    (hne : Germ.coeRingHom D.toFilter z ≠ 0) :
    ∃ n : ℕ, ∀ᶠ i in D.toFilter, ∃ a b : Polynomial K,
      a.natDegree ≤ n ∧ b.natDegree ≤ n ∧ z i = aeval t a / aeval t b := by
  obtain ⟨n, hn⟩ := bounded_equation hz hne
  refine ⟨n, ?_⟩
  filter_upwards [hn] with i hi
  obtain ⟨q, hq, h0, he⟩ := hi
  exact exists_fraction_of_root ht hL hq h0 he

end HilbertianFields.FunctionFields
