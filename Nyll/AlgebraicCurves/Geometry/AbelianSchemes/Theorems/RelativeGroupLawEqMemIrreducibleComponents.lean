/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import Nyll.SchemeTheory.Sheaves.IdealSheafDataReducedSubschemeVanishingIdealLeKer
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj

import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.IdentityComponent
import StacksFrontier.AlgebraicGeometry.GroupScheme.ZPowEtaleInvertible

/-! # Uniqueness of the component through a rational group point -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

/-- A homeomorphism carries the unique component at one point to the
unique component at its image, by maximality of irreducible subsets. -/
private theorem componentAtImage {X : Type*} [TopologicalSpace X] (τ : X ≃ₜ X)
    {x : X} (unique : ∃! C : irreducibleComponents X, x ∈ (C : Set X))
    {Z Z' : Set X} (a : Z ∈ irreducibleComponents X) (b : Z' ∈ irreducibleComponents X)
    (hx : τ x ∈ Z) (hx' : τ x ∈ Z') : Z = Z' := by
  obtain ⟨C, _, only⟩ := unique
  have eq {D : Set X} (comp : D ∈ irreducibleComponents X) (mem : τ x ∈ D) :
      D = τ '' (C : Set X) := by
    obtain ⟨W, hw, incl⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (comp.1.image τ.symm τ.symm.continuous.continuousOn)
    have atX : x ∈ W := incl ⟨τ x, mem, τ.symm_apply_apply x⟩
    have same : W = C.val := congrArg Subtype.val (only ⟨W, hw⟩ atX)
    have subset : D ⊆ τ '' (C : Set X) := by
      intro d hd
      exact ⟨τ.symm d, same ▸ incl ⟨d, hd, rfl⟩, τ.apply_symm_apply d⟩
    exact subset.antisymm (comp.2 (C.property.1.image τ τ.continuous.continuousOn) subset)
  exact (eq a hx).trans (eq b hx').symm

theorem eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem
    (k : Type u) [Field k] [IsAlgClosed k] {N : Scheme.{u}} {gN : N ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType gN] (LN : RelativeGroupLaw k gN)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN)
    {Z Z' : Set N} (hZ : Z ∈ irreducibleComponents N) (hZ' : Z' ∈ irreducibleComponents N)
    (hx : x.val (IsLocalRing.closedPoint k) ∈ Z) (hx' : x.val (IsLocalRing.closedPoint k) ∈ Z') :
    Z = Z' := by
  let : GrpObj (Over.mk gN) := LN.grpObjOverMk
  let u : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk gN := Over.homMk x.val x.property
  let iso : N ≅ N := (Over.forget _).mapIso (GrpObj.mulRight u)
  have move : (η[Over.mk gN]).left ≫ iso.hom = x.val :=
    congrArg Over.Hom.left (Stacks.Groupoids.unit_comp_mulRight_hom (Over.mk gN) u)
  have point := congrArg (fun φ : Spec (.of k) ⟶ N => φ (IsLocalRing.closedPoint k)) move
  dsimp only at point
  erw [Scheme.Hom.comp_apply] at point
  exact componentAtImage iso.hom.homeomorph
    (existsUnique_irreducibleComponent_containing_identity gN) hZ hZ'
    (point.symm ▸ hx) (point.symm ▸ hx')

end GoodReductionJacobian.RelativeGroupLaw
