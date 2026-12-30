/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Topology.JacobsonSpace

/-! # Detecting translates by triples with product one

The key input is that every rational point of an integral group splits
as a product of two points in any prescribed nonempty open.
-/

@[expose] public section

namespace AlgebraicGeometry.Scheme

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

universe u

private theorem triple_detection {A : Type*} [CommGroup A] (D : A → Prop)
    (split : ∀ c, ∃ x, ¬ D x ∧ ¬ D (x⁻¹ * c))
    (a y z : A) (test : ∀ b, (D (y * a) ∨ D (y * b) ∨ D (y * (a * b)⁻¹)) →
      D (z * a) ∨ D (z * b) ∨ D (z * (a * b)⁻¹)) (hit : D (y * a)) : D (z * a) := by
  obtain ⟨x, hx, hy⟩ := split (z * z * a⁻¹)
  refine (test (z⁻¹ * x) (.inl hit)).resolve_right ?_
  rw [mul_inv_cancel_left, show z * (a * (z⁻¹ * x))⁻¹ = x⁻¹ * (z * z * a⁻¹) by
    rw [mul_inv_rev, mul_inv_rev, inv_inv]
    ac_rfl]
  exact not_or.mpr ⟨hx, hy⟩

theorem forall_mem_iff_of_subset_union_preimage_or_disjoint
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t] [IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (D : Set X) (hD : IsClosed D) (hD' : D ≠ Set.univ) (Z : Set X)
    (h : ∀ a b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Z ⊆ ((𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ b)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (a * b)⁻¹)).left.base
              ⁻¹' D) ∨
      Disjoint Z ((𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)).left.base
        ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ b)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (a * b)⁻¹)).left.base
              ⁻¹' D))
    (z z' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t)
    (hz : z.left.base (IsLocalRing.closedPoint k) ∈ Z) (hz' : z'.left.base (IsLocalRing.closedPoint
      k) ∈ Z)
    (d : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    d.left.base (IsLocalRing.closedPoint k) ∈ D ↔ (d * (z⁻¹ * z')).left.base
      (IsLocalRing.closedPoint k) ∈ D := by
  let A := Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk t
  let pt : A → X := fun x => x.left (IsLocalRing.closedPoint k)
  let D₀ : A → Prop := fun x => pt x ∈ D
  have find : ∀ W : Set X, IsOpen W → W.Nonempty → ∃ x : A, pt x ∈ W := by
    intro W op ne
    have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace t
    obtain ⟨x, hw, closed⟩ := nonempty_inter_closedPoints ne op.isLocallyClosed
    refine ⟨Over.homMk (pointOfClosedPoint t x closed) (pointOfClosedPoint_comp t x closed), ?_⟩
    change pointOfClosedPoint t x closed (IsLocalRing.closedPoint k) ∈ W
    erw [pointOfClosedPoint_apply]
    exact hw
  let const := fun (a : A) => CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a
  have eval : ∀ x a : A, x ≫ const a = a := by
    intro x a
    unfold const
    rw [← Category.assoc, SemiCartesianMonoidalCategory.comp_toUnit,
      show CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (.of k)))) = 𝟙 _ from
        Subsingleton.elim _ _, Category.id_comp]
  have split : ∀ c, ∃ x, ¬ D₀ x ∧ ¬ D₀ (x⁻¹ * c) := by
    intro c
    let j := (𝟙 (Over.mk t))⁻¹ * const c
    have action (x : A) : j.left (pt x) = pt (x⁻¹ * c) := by
      change pt (x ≫ j) = _
      dsimp only [j]
      rw [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id, eval]
    have ne : (Dᶜ).Nonempty := (Set.ne_univ_iff_exists_notMem D).mp hD'
    have ne' : (j.left ⁻¹' Dᶜ).Nonempty := by
      obtain ⟨v, hv⟩ := find _ hD.isOpen_compl ne
      refine ⟨pt (c * v⁻¹), ?_⟩
      change j.left (pt (c * v⁻¹)) ∈ Dᶜ
      rw [action, mul_inv_rev, inv_inv, inv_mul_cancel_right]
      exact hv
    have op := hD.isOpen_compl.preimage j.left.continuous
    obtain ⟨x, hx, hj⟩ := find _ (hD.isOpen_compl.inter op)
      (nonempty_preirreducible_inter hD.isOpen_compl op ne ne')
    exact ⟨x, hx, show pt (x⁻¹ * c) ∈ Dᶜ from (action x) ▸
      (show j.left (pt x) ∈ Dᶜ from hj)⟩
  let a := z⁻¹ * d
  have test (b : A) :
      (D₀ (z * a) ∨ D₀ (z * b) ∨ D₀ (z * (a * b)⁻¹)) ↔
        D₀ (z' * a) ∨ D₀ (z' * b) ∨ D₀ (z' * (a * b)⁻¹) := by
    let U := fun (r : A) => (𝟙 (Over.mk t) * const r).left ⁻¹' D
    have act (x r : A) : pt x ∈ U r ↔ D₀ (x * r) := by
      change D₀ (x ≫ (𝟙 (Over.mk t) * const r)) ↔ _
      rw [MonObj.comp_mul, Category.comp_id, eval]
    simp only [← act]
    rw [← or_assoc, ← or_assoc]
    rcases h a b with sub | dis
    · exact iff_of_true (sub hz) (sub hz')
    · exact iff_of_false (Set.disjoint_left.mp dis hz) (Set.disjoint_left.mp dis hz')
  have eq : z' * a = d * (z⁻¹ * z') := by
    dsimp only [a]
    ac_rfl
  change D₀ d ↔ D₀ (d * (z⁻¹ * z'))
  have back : z * a = d := mul_inv_cancel_left z d
  have result : D₀ (z * a) ↔ D₀ (z' * a) :=
    ⟨triple_detection D₀ split a z z' fun b => (test b).mp,
      triple_detection D₀ split a z' z fun b => (test b).mpr⟩
  rwa [back, eq] at result

end AlgebraicGeometry.Scheme
