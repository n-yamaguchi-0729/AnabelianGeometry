/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Tamagawa
public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProCQuotient

/-!
# Geometrically pro-C quotients over Hilbertian fields

The arithmetic projection is unchanged after reducing the geometric
kernel to its maximal pro-C quotient. The geometric image is singled out
by all topologically finitely generated closed normal subgroups.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups ProCGroups.ProC ProCGroups.FiniteGeneration

universe u

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  (C : FiniteGroupClass.{u}) (π : P →ₜ* Gal(Ω/K)) (hπ : Function.Surjective π)

include hπ

/-- Every topologically finitely generated normal subgroup of the
geometrically pro-C quotient has trivial arithmetic image. -/
theorem IsHilbertian.normal_le_geometricProC (hK : IsHilbertian K)
    {N : Subgroup (ArithmeticProCQuotient C π.toMonoidHom.ker)} [N.Normal]
    (hN : TopologicallyFinitelyGenerated N) :
    N ≤ (arithmeticProCGeometricMap C π.toMonoidHom.ker).toMonoidHom.range := by
  rw [arithmeticProCGeometricMap_range_eq_ker]
  exact le_ker_of_finitelyGenerated _
    (arithmeticProCProjection_surjective C π hπ).denseRange
    (fun A hA => by
      have : A.Normal := hA.1
      exact hK.normal_eq_bot_of_finitelyGenerated hA.2.2) hN

/-- Tamagawa's characterization carries over to any geometric pro-C
quotient of a topologically finitely generated geometric group. -/
theorem IsHilbertian.isGreatest_geometricProC (hK : IsHilbertian K)
    (hD : TopologicallyFinitelyGenerated π.toMonoidHom.ker) :
    IsGreatest (finitelyGeneratedClosedNormals (ArithmeticProCQuotient C π.toMonoidHom.ker))
      (arithmeticProCGeometricMap C π.toMonoidHom.ker).toMonoidHom.range := by
  rw [arithmeticProCGeometricMap_range_eq_ker]
  refine hK.isGreatest_ker_of_sepClosure _ (arithmeticProCProjection_surjective C π hπ) ?_
  rw [arithmeticProCProjection_ker]
  exact topologicallyFinitelyGenerated_of_continuousSurjective _
    (subgroupImage_surjective _ _) hD

/-- It suffices that the maximal pro-C quotient itself be finitely
generated. This version also applies when the full geometric group
has infinite topological rank. -/
theorem IsHilbertian.isGreatest_geometricProC_iff [T2Space P]
    [CompactSpace π.toMonoidHom.ker]
    (hK : IsHilbertian K) :
    IsGreatest (finitelyGeneratedClosedNormals (ArithmeticProCQuotient C π.toMonoidHom.ker))
        (arithmeticProCGeometricMap C π.toMonoidHom.ker).toMonoidHom.range ↔
      TopologicallyFinitelyGenerated
        (π.toMonoidHom.ker ⧸ proCResidualCore C π.toMonoidHom.ker) := by
  rw [arithmeticProCGeometricMap_range_eq_ker]
  let e := arithmeticProCGeometricEquiv C π
  constructor
  · intro h
    exact topologicallyFinitelyGenerated_of_continuousSurjective
      (ContinuousMonoidHom.ofClass e.symm) e.symm.surjective h.1.2.2
  intro h
  exact hK.isGreatest_ker_of_sepClosure _ (arithmeticProCProjection_surjective C π hπ)
    (topologicallyFinitelyGenerated_of_continuousSurjective
      (ContinuousMonoidHom.ofClass e) e.surjective h)

end HilbertianFields
