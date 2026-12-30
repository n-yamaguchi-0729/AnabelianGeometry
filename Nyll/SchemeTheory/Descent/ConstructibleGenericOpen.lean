/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.Topology.Sober

/-! # Avoiding constructible images on an open containing the generic point -/

@[expose] public section

open Set Topology

namespace Topology.IsConstructible

/-- Membership in a constructible set is constant on some open neighborhood
of a generic point of the space. -/
theorem exists_open_generic_membership_const {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsConstructible s) {η : X} (hη : IsGenericPoint η (univ : Set X)) :
    ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ x ∈ U, x ∈ s ↔ η ∈ s := by
  refine hs.empty_union_induction (p := fun s _ ↦
    ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ x ∈ U, x ∈ s ↔ η ∈ s) ?_ ?_ ?_
  · intro W hW _
    by_cases h : η ∈ W
    · exact ⟨W, hW, h, fun x hx ↦ iff_of_true hx h⟩
    · refine ⟨univ, isOpen_univ, mem_univ η, fun x _ ↦ iff_of_false ?_ h⟩
      intro hx
      exact h ((hη.mem_open_set_iff hW).mpr ⟨x, mem_univ x, hx⟩)
  · rintro s _ t _ ⟨U, hU, hηU, hconstU⟩ ⟨V, hV, hηV, hconstV⟩
    exact ⟨U ∩ V, hU.inter hV, ⟨hηU, hηV⟩, fun x hx ↦
      or_congr (hconstU x hx.1) (hconstV x hx.2)⟩
  · rintro s _ ⟨U, hU, hηU, hconst⟩
    exact ⟨U, hU, hηU, fun x hx ↦ not_congr (hconst x hx)⟩

end Topology.IsConstructible

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

/-- A constructible subset of a finite presentation source whose image misses
the generic point can be avoided after restricting the base to a nonempty open. -/
theorem exists_generic_open_disjoint_image {X Y : Scheme} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [CompactSpace Y] [QuasiSeparatedSpace Y]
    {s : Set X} (hs : IsConstructible s) {η : Y} (hη : IsGenericPoint η (univ : Set Y))
    (h : η ∉ f '' s) : ∃ U : Y.Opens, η ∈ U ∧ Disjoint (U : Set Y) (f '' s) := by
  obtain ⟨U, hU, hηU, hconst⟩ :=
    (f.isConstructible_image hs).exists_open_generic_membership_const hη
  refine ⟨⟨U, hU⟩, hηU, Set.disjoint_left.mpr ?_⟩
  intro y hy hy'
  exact h ((hconst y hy).mp hy')

/-- Finitely many constructible images covering the generic fiber continue
to cover every point over some open neighborhood of the generic point. -/
theorem exists_generic_open_covered_by_ranges {X Y : Scheme} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace X] [QuasiSeparatedSpace X] {ι : Type*} [Finite ι]
    {Z : ι → Scheme} (g : ∀ i, Z i ⟶ X) [∀ i, LocallyOfFinitePresentation (g i)]
    [∀ i, QuasiCompact (g i)] {η : Y} (hη : IsGenericPoint η (univ : Set Y))
    (hcover : ∀ x : X, f x = η → ∃ i, x ∈ Set.range (g i)) :
    ∃ U : Y.Opens, η ∈ U ∧ ∀ x : X, f x ∈ U → ∃ i, x ∈ Set.range (g i) := by
  let s := ⋃ i, Set.range (g i)
  have hs : IsConstructible s := IsConstructible.iUnion fun i ↦ by
    rw [← Set.image_univ]
    exact (g i).isConstructible_image IsConstructible.univ
  have hbad : η ∉ f '' sᶜ := by
    rintro ⟨x, hx, hxη⟩
    exact hx (Set.mem_iUnion.mpr (hcover x hxη))
  obtain ⟨U, hηU, hU⟩ := f.exists_generic_open_disjoint_image hs.compl hη hbad
  refine ⟨U, hηU, fun x hx ↦ Set.mem_iUnion.mp ?_⟩
  by_contra hxs
  exact Set.disjoint_left.mp hU hx ⟨x, hxs, rfl⟩

end AlgebraicGeometry.Scheme.Hom
