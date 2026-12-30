/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.Connected.Clopen

import StacksFrontier.AlgebraicGeometry.Etale.UnramifiedTopological.Sections

/-!
# Descent of finite etale sections through connected fibres

An open surjection with connected fibres descends every clopen subset.
Applied to the image of a section of a finite etale cover after base change,
this constructs a clopen subscheme of the original cover. Its degree is one
because degree one is detected after surjective base change. Its inverse
therefore gives the actual descended section. No connectedness assumption
on either scheme is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- Clopen subsets descend along an open map with connected geometric fibres. -/
theorem exists_isClopen_preimage_eq_of_universallyOpen_geometricallyConnected
    {X S : Scheme.{u}} (f : X ⟶ S) [UniversallyOpen f] [GeometricallyConnected f]
    (V : Set X) (hV : IsClopen V) :
    ∃ U : Set S, IsClopen U ∧ f ⁻¹' U = V := by
  have agree {x y : X} (e : f x = f y) (hx : x ∈ V) : y ∈ V :=
    (f.isConnected_preimage_singleton (f y)).isPreconnected.subset_isClopen hV
      ⟨x, e, hx⟩ (show y ∈ f ⁻¹' {f y} from rfl)
  have complement : (f '' V)ᶜ = f '' Vᶜ := by
    ext s
    constructor
    · intro hs
      obtain ⟨x, rfl⟩ := f.surjective s
      exact ⟨x, fun hx ↦ hs ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      exact hx (agree e hy)
  refine ⟨f '' V, ⟨isOpen_compl_iff.mp ?_, f.isOpenMap V hV.isOpen⟩,
    Set.Subset.antisymm ?_ (fun x hx ↦ ⟨x, hx, rfl⟩)⟩
  · rw [complement]
    exact f.isOpenMap _ hV.isClosed.isOpen_compl
  · rintro x ⟨y, hy, e⟩
    exact agree e hy

private theorem isIso_of_isIso_pullback_of_surjective
    {X Y S : Scheme.{u}} (f : X ⟶ S) [Surjective f]
    (π : Y ⟶ S) [IsFinite π] [Etale π]
    (h : IsIso (pullback.snd π f)) : IsIso π := by
  apply (Scheme.Hom.isIso_iff_finrank_eq π).mpr
  funext s
  obtain ⟨x, rfl⟩ := f.surjective s
  exact (Scheme.Hom.finrank_pullback_snd π f x).symm.trans
    (congrFun (Scheme.Hom.finrank_eq_one_of_isIso (pullback.snd π f)) x)

/-- A section descends when its clopen image descends and base change detects whether the
resulting finite étale restriction is an isomorphism. -/
theorem exists_section_of_clopen_descent
    {X Y S : Scheme.{u}} (f : X ⟶ S) (π : Y ⟶ S) [IsFinite π] [Etale π]
    (a : X ⟶ Y) (ha : a ≫ π = f)
    (hClopen : ∀ V : (pullback π f).Opens, IsClopen (V : Set ↥(pullback π f)) →
      ∃ U : Y.Opens, IsClosed (U : Set Y) ∧ (pullback.fst π f) ⁻¹ᵁ U = V)
    (hIso : ∀ (U : Y.Opens) [IsClosedImmersion U.ι],
      IsIso (pullback.snd (U.ι ≫ π) f) → IsIso (U.ι ≫ π)) :
    ∃ t : S ⟶ Y, t ≫ π = 𝟙 S ∧ f ≫ t = a := by
  let b : X ⟶ pullback π f := pullback.lift a (𝟙 X) (by rw [ha, Category.id_comp])
  have proj : b ≫ pullback.fst π f = a := pullback.lift_fst _ _ _
  have section_eq : b ≫ pullback.snd π f = 𝟙 X := pullback.lift_snd _ _ _
  have : Unramified (pullback.snd π f) :=
    (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).2
      ⟨inferInstance, inferInstance⟩
  obtain ⟨ho, hc⟩ := Unramified.section_isOpenImmersion_and_isClosedImmersion _ b section_eq
  obtain ⟨U, closed, preimage⟩ := hClopen b.opensRange
    ⟨b.isClosedEmbedding.isClosed_range, b.opensRange.isOpen⟩
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion U.ι
    (by rw [Scheme.Opens.range_ι]; exact closed)
  have range : Set.range a ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hx : b x ∈ (pullback.fst π f) ⁻¹ᵁ U := by
      rw [preimage]
      exact ⟨x, rfl⟩
    change pullback.fst π f (b x) ∈ U at hx
    rwa [← Scheme.Hom.comp_apply, proj] at hx
  let c := IsOpenImmersion.lift U.ι a range
  have fac : c ≫ U.ι = a := IsOpenImmersion.lift_fac U.ι a range
  have graph : IsPullback c b U.ι (pullback.fst π f) :=
    IsOpenImmersion.isPullback c b U.ι (pullback.fst π f) (proj.trans fac.symm)
      (by rw [Scheme.Opens.opensRange_ι]; exact preimage)
  have square := graph.paste_vert (IsPullback.of_hasPullback π f)
  rw [section_eq] at square
  have : IsIso (U.ι ≫ π) := hIso U (by
    rw [← square.isoPullback_inv_snd, Category.comp_id]
    infer_instance)
  refine ⟨inv (U.ι ≫ π) ≫ U.ι, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_hom_id]
  · have eq := square.w.trans (Category.id_comp f)
    rw [← Category.assoc, ← (IsIso.eq_comp_inv _).mpr eq, fac]

/-- Every section of a finite étale cover after a universally open base change
with connected geometric fibres descends to the original base. -/
theorem exists_section_descent_of_universallyOpen_geometricallyConnected
    {X Y S : Scheme.{u}} (f : X ⟶ S) [UniversallyOpen f] [GeometricallyConnected f]
    (π : Y ⟶ S) [IsFinite π] [Etale π]
    (a : X ⟶ Y) (ha : a ≫ π = f) :
    ∃ t : S ⟶ Y, t ≫ π = 𝟙 S ∧ f ≫ t = a := by
  refine exists_section_of_clopen_descent f π a ha ?_ ?_
  · intro V hV
    obtain ⟨U, hU, hUV⟩ := exists_isClopen_preimage_eq_of_universallyOpen_geometricallyConnected
      (pullback.fst π f) V hV
    exact ⟨⟨U, hU.isOpen⟩, hU.isClosed, TopologicalSpace.Opens.ext hUV⟩
  · intro U _ h
    exact isIso_of_isIso_pullback_of_surjective f (U.ι ≫ π) h

end AlgebraicGeometry
