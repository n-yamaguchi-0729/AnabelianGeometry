/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.Coordinates
public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.SimpleRoots

/-!
# Relative separable closure after adjoining indeterminates

If an infinite field is relatively separably closed in an extension,
it remains so after adjoining a common algebraically independent family.
No restriction on the cardinality of the family is needed.
-/

@[expose] public section

namespace HilbertianFields

open MvPolynomial RationalDescent

universe u v w

/-- Adjoining algebraically independent elements to both fields preserves
relative separable closedness over an infinite ground field. -/
theorem mem_adjoin_of_isSeparable
    {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E] [Infinite F] {ι : Type w}
    (L : IntermediateField F E)
    (hL : ∀ z : L, IsSeparable F z → z ∈ (⊥ : IntermediateField F L))
    {x : ι → E} (hx : AlgebraicIndependent L x)
    {b : E} (hb : b ∈ L ⊔ IntermediateField.adjoin F (Set.range x))
    (hs : IsSeparable (IntermediateField.adjoin F (Set.range x)) b) :
    b ∈ IntermediateField.adjoin F (Set.range x) := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup] at hb
  change b ∈ IntermediateField.adjoin L (Set.range x) at hb
  obtain ⟨P, Q, hQ, hP⟩ := exists_fraction hb
  have hQ' : Q ≠ 0 := fun he ↦ hQ (by rw [he, map_zero])
  let w : (ι → F) → L := fun t ↦
    eval (algebraMap F L ∘ t) P / eval (algebraMap F L ∘ t) Q
  have hw : OnOpen L fun t : ι → F ↦ Specializes x (algebraMap F L ∘ t) b (w t) := by
    apply (OnOpen.ne_zero hQ').mono
    intro t ht
    exact ⟨P, Q, ht, hP, (div_mul_cancel₀ _ ht).symm⟩
  have hg : OnOpen L fun t : ι → F ↦ ∃ c : F,
      eval (algebraMap F L ∘ t) P = algebraMap F L c * eval (algebraMap F L ∘ t) Q := by
    apply ((specialize_separable hx hw hs).and (OnOpen.ne_zero hQ')).mono
    rintro t ⟨ht, htQ⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hL (w t) ht)
    exact ⟨c, (div_eq_iff htQ).mp hc.symm⟩
  obtain ⟨A, B, hB, he⟩ := exists_ground_fraction hQ' hg
  have hBx : aeval x B ≠ 0 := by
    intro hz
    exact hB (hx (by rw [aeval_map_algebraMap, hz, map_zero]))
  apply (IntermediateField.mem_adjoin_range_iff F x b).mpr
  refine ⟨A, B, (eq_div_iff hBx).mpr ?_⟩
  apply mul_right_cancel₀ hQ
  have h := congrArg (aeval x) he
  rw [map_mul, map_mul, aeval_map_algebraMap, aeval_map_algebraMap, hP, mul_right_comm] at h
  exact h

end HilbertianFields
