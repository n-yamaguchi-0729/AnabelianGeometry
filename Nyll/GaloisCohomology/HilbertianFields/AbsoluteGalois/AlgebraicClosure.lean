/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.NormalSubgroups
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Nyll.ValuedFieldTheory.Valuation.Completion.SeparableClosureAutTopology

/-!
# The algebraic-closure model of the absolute Galois group

Restriction to the separable closure transfers the subgroup results
to Mathlib's bundled absolute Galois group, including in positive
characteristic.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients

universe u

variable {K : Type u} [Field K]

/-- The absolute Galois group in the algebraic-closure model is not
small, even over an imperfect Hilbertian field. -/
theorem IsHilbertian.absolute_not_small (hK : IsHilbertian K) :
    ¬ HasFiniteOpenSubgroupsOfIndex (Field.absoluteGaloisGroup K) := by
  let e : Field.absoluteGaloisGroup K ≃ₜ* Gal(SeparableClosure K/K) :=
    ValuationTheory.Completion.separableClosureAutContinuousEquiv K
  exact fun hs ↦ hK.not_small (SeparableClosure K)
    (small_of_denseRange e.toContinuousMonoidHom e.surjective.denseRange hs)

/-- A Hilbertian field cannot have topologically finitely generated
absolute Galois group. -/
theorem IsHilbertian.absolute_not_finitelyGenerated (hK : IsHilbertian K) :
    ¬ TopologicallyFinitelyGenerated (Field.absoluteGaloisGroup K) := by
  have : CompactSpace (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure K/K))
  exact fun h ↦ hK.absolute_not_small
    (hasFiniteOpenSubgroupsOfIndex_of_topologicallyFinitelyGenerated h)

/-- No nontrivial normal subgroup of the absolute Galois group of a
Hilbertian field is contained in a small subgroup. The comparison
with the separable closure avoids any perfectness hypothesis. -/
theorem IsHilbertian.absolute_normal_eq_bot_of_le_small (hK : IsHilbertian K)
    {N H : Subgroup (Field.absoluteGaloisGroup K)} [N.Normal] (hle : N ≤ H)
    (hs : HasFiniteOpenSubgroupsOfIndex H) : N = ⊥ := by
  let e : Field.absoluteGaloisGroup K ≃ₜ* Gal(SeparableClosure K/K) :=
    ValuationTheory.Completion.separableClosureAutContinuousEquiv K
  let f := e.toContinuousMonoidHom
  have : (N.map f.toMonoidHom).Normal := ‹N.Normal›.map _ e.surjective
  apply (N.map_eq_bot_iff_of_injective (f := f.toMonoidHom) e.injective).mp
  exact hK.normal_eq_bot_of_le_small (Subgroup.map_mono hle) (small_map f hs)

/-- A topologically finitely generated normal subgroup of the
absolute Galois group of a Hilbertian field is trivial. -/
theorem IsHilbertian.absolute_normal_eq_bot_of_finitelyGenerated (hK : IsHilbertian K)
    {N : Subgroup (Field.absoluteGaloisGroup K)} [N.Normal]
    (hg : TopologicallyFinitelyGenerated N) : N = ⊥ := by
  have : CompactSpace (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure K/K))
  have : CompactSpace N.topologicalClosure :=
    N.isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.compactSpace
  exact hK.absolute_normal_eq_bot_of_le_small N.le_topologicalClosure
    (hasFiniteOpenSubgroupsOfIndex_of_topologicallyFinitelyGenerated
      (finitelyGenerated_topologicalClosure hg))

/-- In the algebraic-closure model, every open subgroup of the absolute
Galois group of a Hilbertian field has trivial centralizer. -/
theorem IsHilbertian.absolute_isSlim (hK : IsHilbertian K) :
    IsSlim (Field.absoluteGaloisGroup K) := by
  have : CompactSpace (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure K/K))
  apply isSlim_of_no_finitelyGeneratedClosedNormals
  intro N hN
  have : N.Normal := hN.1
  exact hK.absolute_normal_eq_bot_of_finitelyGenerated hN.2.2

end HilbertianFields
