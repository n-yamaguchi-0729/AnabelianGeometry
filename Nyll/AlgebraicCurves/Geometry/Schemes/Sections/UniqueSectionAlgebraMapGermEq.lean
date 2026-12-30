/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Topology.Sober

/-! # Regular representatives of a rational function

Glue over the family of all local representatives. This works without
choosing neighbourhoods and includes the empty open.
-/

public section
universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X]

/-- A section represents the specified rational function at every point. -/
@[expose] def RepresentsOn (s : X.functionField) {U : X.Opens} (f : Γ(X, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U),
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx f) = s

namespace RepresentsOn

variable {s : X.functionField} {U V : X.Opens} {f g : Γ(X, U)}

theorem restrict (hf : RepresentsOn s f) (i : V ⟶ U) :
    RepresentsOn s (X.presheaf.map i.op f) := by
  intro x hx
  rw [TopCat.Presheaf.germ_res_apply]
  exact hf _ _

theorem unique (hf : RepresentsOn s f) (hg : RepresentsOn s g) : f = g := by
  apply TopCat.Presheaf.IsSheaf.section_ext X.IsSheaf
  intro x hx
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have eq := (hf x hx).trans (hg x hx).symm
  rw [X.algebraMap_germ_eq_germToFunctionField hx,
    X.algebraMap_germ_eq_germToFunctionField hx] at eq
  exact ⟨U, le_rfl, hx, congrArg (X.presheaf.map (homOfLE le_rfl).op)
    (X.germToFunctionField_injective U eq)⟩

end RepresentsOn

theorem existsUnique_section_algebraMap_germ_eq_of_forall_mem_range
    (W : X.Opens) (s : X.functionField)
    (hs : ∀ x ∈ W, s ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃! u : Γ(X, W), ∀ (x : X) (hx : x ∈ W),
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W x hx u) = s := by
  let I := Σ U : X.Opens, {f : Γ(X, U) // U ≤ W ∧ RepresentsOn s f}
  let V : I → X.Opens := Sigma.fst
  let t : ∀ i : I, Γ(X, V i) := fun i => i.2.val
  have localRep (i : I) : RepresentsOn s (t i) := i.2.property.2
  have cover : W ≤ ⨆ i, V i := by
    intro x hx
    obtain ⟨a, ha⟩ := hs x hx
    obtain ⟨U, le, hxU, f, hf⟩ := X.presheaf.exists_le_germ_eq a hx
    have : Nonempty U := ⟨⟨x, hxU⟩⟩
    have rep : RepresentsOn s f := by
      intro y hy
      rw [X.algebraMap_germ_eq_germToFunctionField hy,
        ← X.algebraMap_germ_eq_germToFunctionField hxU, hf]
      exact ha
    exact Opens.mem_iSup.mpr ⟨⟨U, f, le, rep⟩, hxU⟩
  let inclusion (i : I) : V i ⟶ W := homOfLE i.2.property.1
  obtain ⟨u, hu, unique⟩ := X.sheaf.existsUnique_gluing' V W inclusion cover t
    (fun i j => ((localRep i).restrict (homOfLE (inf_le_left : V i ⊓ V j ≤ V i))).unique
      ((localRep j).restrict (homOfLE (inf_le_right : V i ⊓ V j ≤ V j))))
  refine ⟨u, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover hx)
    have h := localRep i x hi
    have res : X.presheaf.map (inclusion i).op u = t i := hu i
    rw [← res, TopCat.Presheaf.germ_res_apply] at h
    exact h
  · intro v hv
    exact unique v fun i => (RepresentsOn.restrict (s := s) (f := v) hv (inclusion i)).unique
      (localRep i)

theorem exists_unit_section_algebraMap_germ_eq (W : X.Opens) (s : X.functionField) (hs0 : s ≠ 0)
    (hs : ∀ x ∈ W, s ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range)
    (hs' : ∀ x ∈ W, s⁻¹ ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ u : Γ(X, W), RepresentsOn s u ∧ IsUnit u := by
  obtain ⟨f, hf, _⟩ := existsUnique_section_algebraMap_germ_eq_of_forall_mem_range W s hs
  obtain ⟨g, hg, _⟩ := existsUnique_section_algebraMap_germ_eq_of_forall_mem_range W _ hs'
  refine ⟨f, hf, IsUnit.of_mul_eq_one g (RepresentsOn.unique (X := X) (U := W) (s := 1) ?_ ?_)⟩
  · intro x hx
    rw [map_mul, map_mul, hf x hx, hg x hx, mul_inv_cancel₀ hs0]
  · intro x hx
    rw [map_one, map_one]

end AlgebraicGeometry.Scheme
