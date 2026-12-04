/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.FiniteTypeIntegralPlaces

/-! # Degree-one reductions in a prescribed principal open -/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain

namespace AlgebraicNumberTheory.PrimeSelection

/-- The same integral specialization of the original arithmetic
coefficient ring can be chosen to invert any specified finite family
of nonzero coefficients. -/
theorem exists_degreeOne_integral_place_inverting
    (K : Type*) [Field K] [NumberField K] (T : Subalgebra ℤ K) (hT : T.FG)
    (S : Finset T) (hS : ∀ t ∈ S, t ≠ 0) (bad : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∉ bad ∧
      ∃ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) ∧
        v.asIdeal.inertiaDeg ℤ = 1 ∧ Algebra.IsUnramifiedAt ℤ v.asIdeal ∧
        ∃ f : T →+* v.adicCompletionIntegers K,
          (∀ t : T, (f t : v.adicCompletion K) =
            algebraMap K (v.adicCompletion K) (t : K)) ∧
          ∀ t ∈ S, IsUnit (f t) := by
  classical
  let E := S.image fun t : T ↦ (t : K)⁻¹
  let T' := T ⊔ Algebra.adjoin ℤ (E : Set K)
  have hT' : T'.FG := hT.sup (Subalgebra.fg_adjoin_finset E)
  let i : T →ₐ[ℤ] T' := Subalgebra.inclusion le_sup_left
  obtain ⟨q, hq, hbad, v, hv, hdeg, hRam, f, hf⟩ :=
    exists_degreeOne_integral_place K T' hT' bad
  let g := f.comp i.toRingHom
  refine ⟨q, hq, hbad, v, hv, hdeg, hRam, g, fun t => hf (i t), ?_⟩
  intro t ht
  have hMem : (t : K)⁻¹ ∈ T' :=
    (show Algebra.adjoin ℤ (E : Set K) ≤ T' from le_sup_right)
      (Algebra.subset_adjoin (Finset.mem_image_of_mem _ ht))
  let invT : T' := ⟨(t : K)⁻¹, hMem⟩
  have hne : (t : K) ≠ 0 := fun h => hS t ht (Subtype.ext h)
  have hUnit : IsUnit (i t) :=
    IsUnit.of_mul_eq_one invT (Subtype.ext (mul_inv_cancel₀ hne))
  exact hUnit.map f

end AlgebraicNumberTheory.PrimeSelection
