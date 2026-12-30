/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Projections
public import Nyll.GaloisCohomology.HilbertianFields.Galois.RelativeClosure

/-!
# Descent of constants for rational functions in germs

If a ground-field germ is rational in an independent tuple after extending
the constants, linear projection removes the extended constants from the
fraction. Independence keeps the projected denominator nonzero.
-/

@[expose] public section

namespace HilbertianFields

open Filter IntermediateField MvPolynomial

/-- A ground-field germ which is rational over the larger constants in an
independent tuple of ground-field germs is already rational over the
ground field in that tuple. -/
theorem mem_adjoin_of_germMap {M Ω I ι : Type*} [Field M] [Field Ω] [Algebra M Ω]
    {D : Ultrafilter I} {y : ι → Germ D.toFilter M} {b : Germ D.toFilter M}
    (hy : AlgebraicIndependent Ω (germMap (E := Ω) D ∘ y))
    (hb : germMap (E := Ω) D b ∈ adjoin Ω (Set.range (germMap (E := Ω) D ∘ y))) :
    germMap (E := Ω) D b ∈ adjoin M (Set.range (germMap (E := Ω) D ∘ y)) := by
  obtain ⟨P, Q, hQ, hP⟩ := RationalDescent.exists_fraction hb
  obtain ⟨A, B, hB, he⟩ := exists_projected_relation hQ hP
  let f := germMap (K := M) (E := Ω) D
  have hi : AlgebraicIndependent M (f ∘ y) :=
    hy.restrictScalars (algebraMap M Ω).injective
  have hn : aeval (f ∘ y) B ≠ 0 := fun h ↦ hB (algebraicIndependent_iff.mp hi B h)
  refine (mem_adjoin_range_iff M (f ∘ y) (f b)).mpr ⟨A, B, (eq_div_iff hn).mpr ?_⟩
  have h := congrArg f he
  rw [map_mul, comp_aeval_apply, comp_aeval_apply] at h
  exact h.symm

end HilbertianFields
