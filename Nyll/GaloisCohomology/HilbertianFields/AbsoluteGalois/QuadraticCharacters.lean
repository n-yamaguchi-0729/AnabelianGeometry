/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.ProPKernel
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticSpecialization
import Mathlib.GroupTheory.IndexNormal

/-!
# Quadratic characters on open normal subgroups

A necessary finiteness property for topological finite generation is
already strong enough to recognize geometric kernels. It can be checked
on a curve by computing first cohomology on finite Galois covers.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField

variable {G Q : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]

/-- Every open normal subgroup has only finitely many continuous
quadratic characters. -/
def HasFiniteQuadraticCharactersOnOpenNormals (G : Type*) [Group G] [TopologicalSpace G] :
    Prop :=
  ∀ U : OpenNormalSubgroup G, Finite (U →ₜ* Multiplicative (ZMod 2))

/-- The quadratic character condition passes to continuous quotients. -/
theorem HasFiniteQuadraticCharactersOnOpenNormals.of_surjective
    (h : HasFiniteQuadraticCharactersOnOpenNormals G) (f : G →ₜ* Q)
    (hf : Function.Surjective f) : HasFiniteQuadraticCharactersOnOpenNormals Q := by
  intro U
  let H : OpenNormalSubgroup G :=
    { toSubgroup := U.toSubgroup.comap f.toMonoidHom
      isOpen' := U.toOpenSubgroup.isOpen.preimage f.continuous }
  have := h H
  let i : H →ₜ* U :=
    ⟨(f.toMonoidHom.comp H.toSubgroup.subtype).codRestrict U.toSubgroup
      (fun x => x.property), (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  apply finite_characters_of_surjective 2 i
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨x, hy⟩, rfl⟩

/-- A continuous quadratic character realizes every open index-two
subgroup as its kernel. -/
theorem exists_quadraticCharacter_of_index_two [IsTopologicalGroup G]
    (H : Subgroup G) (ho : IsOpen (H : Set G)) (hi : H.index = 2) :
    ∃ χ : G →ₜ* Multiplicative (ZMod 2), χ.toMonoidHom.ker = H := by
  have : H.Normal := Subgroup.normal_of_index_eq_two hi
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology ho
  have hcard : Nat.card (G ⧸ H) = 2 := hi
  have : IsCyclic (G ⧸ H) := isCyclic_of_prime_card hcard
  let e : (G ⧸ H) ≃* Multiplicative (ZMod 2) :=
    mulEquivOfCyclicCardEq (hcard.trans (Nat.card_zmod 2).symm)
  refine ⟨⟨e.toMonoidHom.comp (QuotientGroup.mk' H),
    (continuous_of_discreteTopology (f := e)).comp QuotientGroup.continuous_mk⟩, ?_⟩
  ext x
  change e (QuotientGroup.mk x) = 1 ↔ x ∈ H
  rw [map_eq_one_iff _ e.injective, QuotientGroup.eq_one_iff]

/-- A Hilbertian field has infinitely many quadratic characters. -/
theorem IsHilbertian.infinite_quadraticCharacters {K : Type*} [Field K] (h : IsHilbertian K)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] :
    Infinite (Gal(Ω/K) →ₜ* Multiplicative (ZMod 2)) := by
  refine ⟨fun hf => h.infinite_index_two Ω ?_⟩
  apply (Set.finite_range
    (fun χ : Gal(Ω/K) →ₜ* Multiplicative (ZMod 2) => χ.toMonoidHom.ker)).subset
  exact fun H hH => exists_quadraticCharacter_of_index_two H hH.2.1 hH.2.2

end HilbertianFields
