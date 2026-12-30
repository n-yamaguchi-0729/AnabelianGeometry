/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Sections on convex sets and constant transition elements

On a nonempty convex set a section can be obtained by lifting the
inclusion with one prescribed initial value. Two sections over such
a set are related everywhere by any group element relating their
initial values. Empty sets are allowed in the cover.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Set

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace E]
  {p : E → X} {S U V : Set X}

/-- A surjective covering has a continuous section over every convex subset
of the covered locus. -/
theorem exists_section_on_convex (hcov : IsCoveringMapOn p S) (honto : Function.Surjective p)
    (hU : Convex ℝ U) (hsub : U ⊆ S) :
    ∃ a : C(U, E), ∀ x : U, p (a x) = x.val := by
  by_cases h : U.Nonempty
  · have := hU.contractibleSpace h
    have := hU.locallyPathConnectedSpace
    let x : U := ⟨h.choose, h.choose_spec⟩
    obtain ⟨e, he⟩ := honto x.val
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    obtain ⟨a, ⟨_, ha⟩, _⟩ := hcov.existsUnique_continuousMap_lifts f (a₀ := x) (e₀ := e)
      he (fun y => hsub y.property)
    exact ⟨a, fun y => congrFun ha y⟩
  · obtain ⟨e, _⟩ := honto 0
    exact ⟨ContinuousMap.const U e, fun y => (h ⟨y.val, y.property⟩).elim⟩

variable {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]

private theorem exists_smul_eq_on_convex (hcov : IsCoveringMapOn p S)
    (hbase : ∀ g : G, ∀ x : E, p (g • x) = p x)
    (htrans : ∀ x y : E, p x = p y → ∃ g : G, g • x = y)
    (hU : Convex ℝ U) (hsub : U ⊆ S)
    (a b : C(U, E)) (ha : ∀ x : U, p (a x) = x.val) (hb : ∀ x : U, p (b x) = x.val) :
    ∃ g : G, ∀ x : U, g • a x = b x := by
  by_cases h : U.Nonempty
  · have := hU.contractibleSpace h
    have := hU.locallyPathConnectedSpace
    let x : U := ⟨h.choose, h.choose_spec⟩
    obtain ⟨g, hg⟩ := htrans (a x) (b x) ((ha x).trans (hb x).symm)
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    let c : C(U, E) := ⟨fun y => g • a y, a.continuous.const_smul g⟩
    have hlift := hcov.existsUnique_continuousMap_lifts f (a₀ := x) (e₀ := b x)
      (hb x) (fun y => hsub y.property)
    have he : c = b := hlift.unique
      ⟨hg, funext fun y => (hbase g (a y)).trans (ha y)⟩ ⟨rfl, funext hb⟩
    exact ⟨g, fun y => DFunLike.congr_fun he y⟩
  · exact ⟨1, fun y => (h ⟨y.val, y.property⟩).elim⟩

/-- One group element suffices to pass between two continuous sections
on the entire overlap of two convex sets. No freeness is required. -/
theorem exists_transition_on_overlap (hcov : IsCoveringMapOn p S)
    (hbase : ∀ g : G, ∀ x : E, p (g • x) = p x)
    (htrans : ∀ x y : E, p x = p y → ∃ g : G, g • x = y)
    (hU : Convex ℝ U) (hV : Convex ℝ V) (hsub : U ⊆ S)
    (a : C(U, E)) (b : C(V, E))
    (ha : ∀ x : U, p (a x) = x.val) (hb : ∀ x : V, p (b x) = x.val) :
    ∃ g : G, ∀ x (hu : x ∈ U) (hv : x ∈ V), g • a ⟨x, hu⟩ = b ⟨x, hv⟩ := by
  let i : C(↥(U ∩ V), U) :=
    ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtypeVal.subtype_mk _⟩
  let j : C(↥(U ∩ V), V) :=
    ⟨fun x => ⟨x.val, x.property.2⟩, continuous_subtypeVal.subtype_mk _⟩
  obtain ⟨g, hg⟩ := exists_smul_eq_on_convex hcov hbase htrans (hU.inter hV)
    (inter_subset_left.trans hsub) (a.comp i) (b.comp j)
    (fun x => ha (i x)) (fun x => hb (j x))
  exact ⟨g, fun x hu hv => hg ⟨x, hu, hv⟩⟩

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
