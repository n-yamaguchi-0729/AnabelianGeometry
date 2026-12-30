/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.Topology.Sets.Closeds

/-!
# Reflecting containment of clopen subsets

A clopen immersion defines a finite étale cover. Fullness of pullback
lifts inclusions between the corresponding covers.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteEtale

private def clopenFiniteEtale {X : Scheme.{u}} (U : Clopens X) : FiniteEtale X where
  toComma := Over.mk (Scheme.Opens.ι U.toOpens)
  prop := by
    let : IsClosedImmersion (Scheme.Opens.ι U.toOpens) :=
      IsClosedImmersion.of_isPreimmersion (Scheme.Opens.ι U.toOpens) (by
        rw [Scheme.Opens.range_ι]
        exact U.isClosed)
    change IsFiniteEtale (Scheme.Opens.ι U.toOpens)
    exact IsFiniteEtale.of_stacks ⟨inferInstance, inferInstance⟩

/-- Fullness of finite étale pullback reflects containment of clopen subsets. -/
lemma clopen_subset_of_preimage_subset {X Y : Scheme.{u}} (f : X ⟶ Y)
    [(FiniteEtale.pullback f).Full] (U V : Clopens Y)
    (h : f ⁻¹' (U : Set Y) ⊆ f ⁻¹' (V : Set Y)) :
    (U : Set Y) ⊆ (V : Set Y) := by
  let F := FiniteEtale.pullback f
  let : IsOpenImmersion (clopenFiniteEtale V).hom :=
    inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι V.toOpens))
  have hrange : Set.range (F.obj (clopenFiniteEtale U)).hom ⊆
      Set.range (F.obj (clopenFiniteEtale V)).hom := by
    change Set.range (Limits.pullback.snd (clopenFiniteEtale U).hom f) ⊆
      Set.range (Limits.pullback.snd (clopenFiniteEtale V).hom f)
    rw [Scheme.Pullback.range_snd, Scheme.Pullback.range_snd]
    change f ⁻¹' Set.range (Scheme.Opens.ι U.toOpens) ⊆
      f ⁻¹' Set.range (Scheme.Opens.ι V.toOpens)
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact h
  let : IsOpenImmersion (F.obj (clopenFiniteEtale V)).hom :=
    inferInstanceAs (IsOpenImmersion
      (Limits.pullback.snd (clopenFiniteEtale V).hom f))
  let k : F.obj (clopenFiniteEtale U) ⟶ F.obj (clopenFiniteEtale V) :=
    MorphismProperty.Over.homMk
      (IsOpenImmersion.lift (F.obj (clopenFiniteEtale V)).hom
        (F.obj (clopenFiniteEtale U)).hom hrange)
      (IsOpenImmersion.lift_fac _ _ hrange)
  let a : clopenFiniteEtale U ⟶ clopenFiniteEtale V := F.preimage k
  intro y hy
  obtain ⟨x, hx⟩ := (show y ∈ Set.range (Scheme.Opens.ι U.toOpens) by
    rw [Scheme.Opens.range_ι]
    exact hy)
  have hyV : y ∈ Set.range (Scheme.Opens.ι V.toOpens) := by
    refine ⟨a.left x, ?_⟩
    change (clopenFiniteEtale V).hom (a.left x) = y
    erw [← Scheme.Hom.comp_apply, MorphismProperty.Over.w a]
    exact hx
  rwa [Scheme.Opens.range_ι] at hyV

end AlgebraicGeometry.FiniteEtale
