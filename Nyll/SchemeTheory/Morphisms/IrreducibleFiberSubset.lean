/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.Topology.Irreducible.SingletonComponent

/-! # An irreducible subset through a non-quasi-finite point -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- A point where a morphism locally of finite type is not quasi-finite lies in a
nonsingleton irreducible closed subset above the closure of its image. -/
theorem exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) (hx : ¬ f.QuasiFiniteAt x) :
    ∃ Z : Set X, IsClosed Z ∧ IsIrreducible Z ∧ x ∈ Z ∧ Z ≠ {x} ∧
      Z ⊆ f.base ⁻¹' closure {f.base x} := by
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber] at hx
  let F := f.fiber (f x)
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField (f x))) inferInstance
  have : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian
    (f.fiberToSpecResidueField (f x))
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := F) (x := f.asFiber x) (U := ⊤) trivial
  have : IsAffine U := hU
  have : IsNoetherian (U : Scheme.{u}) := { }
  let u : (U : Scheme.{u}) := ⟨f.asFiber x, hxU⟩
  have hu : ¬ IsOpen ({u} : Set (U : Scheme.{u})) := by
    intro ho
    have hopen := U.isOpen.isOpenMap_subtypeVal _ ho
    erw [Set.image_singleton] at hopen
    exact hx hopen
  let C : Set (U : Scheme.{u}) := irreducibleComponent u
  have huC : u ∈ C := mem_irreducibleComponent
  have hC : IsIrreducible C := isIrreducible_irreducibleComponent
  have hCne : C ≠ {u} := by
    intro heq
    have hcomp : C ∈ irreducibleComponents (U : Scheme.{u}) :=
      irreducibleComponent_mem_irreducibleComponents u
    rw [heq] at hcomp
    exact hu (Stacks.Topology.Irreducible.isOpen_singleton_of_mem_irreducibleComponents
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents u hcomp)
  let g : (U : Scheme.{u}) ⟶ X := U.ι ≫ f.fiberι (f x)
  have hginj : Function.Injective g :=
    (f.fiberι (f x)).isEmbedding.injective.comp U.ι.injective
  have hgx : g u = x := by
    change f.fiberι (f x) (f.asFiber x) = x
    exact f.fiberι_asFiber x
  refine ⟨closure (g '' C), isClosed_closure, (hC.image g g.continuous.continuousOn).closure,
    subset_closure ⟨u, huC, hgx⟩, ?_, ?_⟩
  · intro heq
    apply hCne
    refine Set.Subset.antisymm (fun z hz => ?_) (Set.singleton_subset_iff.mpr huC)
    have hmem : g z ∈ closure (g '' C) := subset_closure ⟨z, hz, rfl⟩
    rw [heq, Set.mem_singleton_iff, ← hgx] at hmem
    exact Set.mem_singleton_iff.mpr (hginj hmem)
  · refine closure_minimal ?_ (isClosed_closure.preimage f.continuous)
    rintro _ ⟨z, -, rfl⟩
    have hmem : g z ∈ Set.range (f.fiberι (f x)) := ⟨U.ι z, rfl⟩
    rw [f.range_fiberι] at hmem
    change f (g z) ∈ closure {f x}
    exact subset_closure hmem

end AlgebraicGeometry.Scheme.Hom
