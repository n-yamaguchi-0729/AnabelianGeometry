/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGeneration.CharacteristicChainsAndIndices
import Nyll.ProCGroups.Completion.DenseQuotients

/-!
# Small groups and their continuous images

Smallness means finiteness of the set of open subgroups of each
given index. We use this property for absolute Galois groups and
for the images of subgroups under arithmetic projections.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups ProCGroups.FiniteGeneration ProCGroups.Generation

variable {G Q : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]

/-- A dense continuous image of a small group has small closure.
The pullback preserves indices and distinguishes open subgroups. -/
theorem small_of_denseRange [IsTopologicalGroup Q] (f : G →ₜ* Q) (hf : DenseRange f)
    (hG : HasFiniteOpenSubgroupsOfIndex G) : HasFiniteOpenSubgroupsOfIndex Q := by
  intro n
  refine Set.Finite.of_injOn (f := Subgroup.comap f.toMonoidHom) ?_ ?_ (hG n)
  · intro H hH
    let e := Completion.cosetEquiv f.toMonoidHom hf (U := H) hH.1
    have : Finite (Q ⧸ H) := hH.2.1
    exact ⟨hH.1.preimage f.continuous, Finite.of_injective _ e.injective,
      (Nat.card_congr e).trans hH.2.2⟩
  · intro H hH J hJ he
    rw [← Completion.closure_map_comap f.toMonoidHom hf (U := H) hH.1,
      ← Completion.closure_map_comap f.toMonoidHom hf (U := J) hJ.1, he]

/-- A small subgroup need not be closed. Its closure is still small. -/
theorem small_topologicalClosure [IsTopologicalGroup G] {H : Subgroup G}
    (hH : HasFiniteOpenSubgroupsOfIndex H) :
    HasFiniteOpenSubgroupsOfIndex H.topologicalClosure := by
  let f : H →ₜ* H.topologicalClosure :=
    ⟨Subgroup.inclusion H.le_topologicalClosure, continuous_subtypeVal.subtype_mk _⟩
  apply small_of_denseRange f _ hH
  exact (denseRange_inclusion_iff (s := (H : Set G)) subset_closure).mpr Set.Subset.rfl

/-- Topological finite generation also passes along homomorphisms with
dense image, by mapping a finite generating set. -/
theorem finitelyGenerated_of_denseRange [IsTopologicalGroup G] [IsTopologicalGroup Q]
    (f : G →ₜ* Q) (hf : DenseRange f) (hG : TopologicallyFinitelyGenerated G) :
    TopologicallyFinitelyGenerated Q := by
  classical
  obtain ⟨s, hs⟩ := hG
  refine ⟨s.image f.toMonoidHom, ?_⟩
  rw [topologicallyGenerates_iff_dense, Finset.coe_image, ← MonoidHom.map_closure,
    Subgroup.coe_map]
  exact hf.dense_image f.continuous (topologicallyGenerates_iff_dense.mp hs)

/-- The closure of a topologically finitely generated subgroup is
topologically finitely generated. -/
theorem finitelyGenerated_topologicalClosure [IsTopologicalGroup G] {H : Subgroup G}
    (hH : TopologicallyFinitelyGenerated H) :
    TopologicallyFinitelyGenerated H.topologicalClosure := by
  let f : H →ₜ* H.topologicalClosure :=
    ⟨Subgroup.inclusion H.le_topologicalClosure, continuous_subtypeVal.subtype_mk _⟩
  apply finitelyGenerated_of_denseRange f _ hH
  exact (denseRange_inclusion_iff (s := (H : Set G)) subset_closure).mpr Set.Subset.rfl

/-- Restriction of a homomorphism to a subgroup, with its image as target. -/
def subgroupImage (f : G →ₜ* Q) (H : Subgroup G) : H →ₜ* H.map f.toMonoidHom where
  toFun x := ⟨f x.val, x.val, x.property, rfl⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)
  continuous_toFun := (f.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Every element of the image is represented by an element of the subgroup. -/
theorem subgroupImage_surjective (f : G →ₜ* Q) (H : Subgroup G) :
    Function.Surjective (subgroupImage f H) := by
  rintro ⟨y, x, hx, he⟩
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

/-- Smallness passes to the image of a subgroup by a continuous homomorphism. -/
theorem small_map [IsTopologicalGroup Q] (f : G →ₜ* Q) {H : Subgroup G}
    (hH : HasFiniteOpenSubgroupsOfIndex H) :
    HasFiniteOpenSubgroupsOfIndex (H.map f.toMonoidHom) :=
  small_of_denseRange _ (subgroupImage_surjective f H).denseRange hH

end HilbertianFields
