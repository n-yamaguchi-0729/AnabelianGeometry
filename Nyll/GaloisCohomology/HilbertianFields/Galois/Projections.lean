/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Ultrapower
public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.Coordinates

/-!
# Linear projection of a rational expression in an ultrapower

Given a relation between polynomials with coefficients in a larger
field, project the relation by a linear functional. Its choice at one
index ensures that the projected denominator is a nonzero polynomial.
-/

@[expose] public section

namespace HilbertianFields

open Filter MvPolynomial

variable {M Ω I ι : Type*} [Field M] [Field Ω] [Algebra M Ω] {D : Ultrafilter I}

/-- Choose representatives for all entries of a tuple of germs. -/
theorem germTuple_surjective (D : Ultrafilter I) :
    Function.Surjective (germTuple (K := M) (ι := ι) D) := by
  intro y
  have h (j : ι) : ∃ g : I → M, Germ.coeRingHom D.toFilter g = y j := by
    exact Germ.inductionOn (y j) fun g ↦ ⟨g, rfl⟩
  choose g hg using h
  exact ⟨fun i j ↦ g j i, funext hg⟩

/-- A fraction relation over a larger field projects to one over the ground
field if both the arguments and the value are ground-field germs. No
independence is needed to obtain a nonzero denominator polynomial. -/
theorem exists_projected_relation {y : ι → Germ D.toFilter M} {b : Germ D.toFilter M}
    {P Q : MvPolynomial ι Ω}
    (hQ : aeval (germMap (E := Ω) D ∘ y) Q ≠ 0)
    (hP : aeval (germMap (E := Ω) D ∘ y) P =
      germMap (E := Ω) D b * aeval (germMap (E := Ω) D ∘ y) Q) :
    ∃ A B : MvPolynomial ι M, B ≠ 0 ∧ aeval y A = b * aeval y B := by
  obtain ⟨x, rfl⟩ := germTuple_surjective D y
  induction b using Germ.inductionOn with
  | _ z =>
    rw [germMap_tuple, aeval_germTuple] at hQ
    rw [germMap_tuple, aeval_germTuple, aeval_germTuple] at hP
    obtain ⟨i, hi⟩ := ((germ_ne_zero_iff D _).mp hQ).exists
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero M hi
    obtain ⟨A, hA⟩ := RationalDescent.exists_coordinate φ P
    obtain ⟨B, hB⟩ := RationalDescent.exists_coordinate φ Q
    refine ⟨A, B, ?_, ?_⟩
    · intro he
      apply hφ
      rw [← hB, he, map_zero]
    · have he : ∀ᶠ j in D.toFilter, eval (algebraMap M Ω ∘ x j) P =
          algebraMap M Ω (z j) * eval (algebraMap M Ω ∘ x j) Q := Germ.coe_eq.mp hP
      rw [aeval_germTuple, aeval_germTuple]
      apply Germ.coe_eq.mpr
      filter_upwards [he] with j hj
      rw [hA, hB, hj, ← Algebra.smul_def, map_smul, smul_eq_mul]

end HilbertianFields
