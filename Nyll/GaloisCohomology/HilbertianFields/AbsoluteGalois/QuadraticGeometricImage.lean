/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticKernel

/-!
# Recognition on the actual geometric pro-C image

The condition on quadratic characters descends from the unreduced
geometric group along both maps to the reduced kernel. No closure
axiom on the class of finite groups is required.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups ProCGroups.ProC

universe u

variable {D : Type*} [Group D] [TopologicalSpace D]
  {P : Type u} [Group P] [TopologicalSpace P]

/-- In an exact sequence the character condition passes from the
geometric term to the kernel of the arithmetic map. -/
theorem HasFiniteQuadraticCharactersOnOpenNormals.ker_of_exact
    {G : Type*} [Group G] [TopologicalSpace G] (h : HasFiniteQuadraticCharactersOnOpenNormals D)
    (i : D →ₜ* P) (π : P →ₜ* G) (he : π.toMonoidHom.ker = i.toMonoidHom.range) :
    HasFiniteQuadraticCharactersOnOpenNormals π.toMonoidHom.ker := by
  rw [he]
  let f : D →ₜ* i.toMonoidHom.range :=
    ⟨i.toMonoidHom.rangeRestrict, i.continuous.subtype_mk _⟩
  exact h.of_surjective f i.toMonoidHom.rangeRestrict_surjective

variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- The reduced geometric image is the largest closed normal subgroup
with finite quadratic characters on its open normal subgroups. -/
theorem IsHilbertian.isGreatest_geometricProC_of_finite_quadraticCharacters
    (hK : IsHilbertian K) (C : FiniteGroupClass.{u})
    (π : P →ₜ* Gal(Ω/K)) (hπ : Function.Surjective π)
    (h : HasFiniteQuadraticCharactersOnOpenNormals π.toMonoidHom.ker) :
    IsGreatest (closedNormalsWithFiniteQuadraticCharacters _)
      (arithmeticProCGeometricMap C π.toMonoidHom.ker).toMonoidHom.range := by
  rw [arithmeticProCGeometricMap_range_eq_ker]
  apply hK.isGreatest_ker_of_finite_quadraticCharacters _
    (arithmeticProCProjection_surjective C π hπ)
  exact h.of_surjective (arithmeticProCGeometricProjection C π)
    ((arithmeticProCGeometricEquiv C π).surjective.comp (QuotientGroup.mk'_surjective _))

end HilbertianFields
