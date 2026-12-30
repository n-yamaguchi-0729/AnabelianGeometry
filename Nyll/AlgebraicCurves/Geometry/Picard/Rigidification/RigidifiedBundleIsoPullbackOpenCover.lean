/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoPullback
public import Mathlib.AlgebraicGeometry.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.ZariskiGluing

/-! # Detecting rigidified isomorphisms on an open cover

Rigidification makes the comparison on each pair of opens canonical.
Full faithfulness of Zariski descent then lifts the entire isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor NeronModelInfra
open AlgebraicGeometry.RelPicard.RigidifiedDescent

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

theorem nonempty_iso_of_pullbackAlong_openCover_of_bijective_sections
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
          (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
          ⊤)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {ι : Type u} {U : ι → Scheme.{u}} (u : ∀ i, U i ⟶ Spec (CommRingCat.of R))
    (f : ∀ i, SchemeHomOver (u i) t) [∀ i, IsOpenImmersion (f i).val]
    (hf : ∀ x : T, ∃ i, x ∈ Set.range (f i).val.base)
    (M₁ M₂ : RigidifiedLineBundle c ε t)
    (h : ∀ i, Nonempty ((M₁.pullbackAlong (f i)).L ≅ (M₂.pullbackAlong (f i)).L)) :
    Nonempty (M₁.L ≅ M₂.L) := by
  let g (i : ι) := baseChangeSnd c (f i)
  have : ∀ i, IsOpenImmersion (g i) := fun i =>
    MorphismProperty.of_isPullback (isPullback_baseChangeSnd_snd c (f i)).flip inferInstance
  let ff := Stacks.Descent.fullyFaithfulToDescentData (f := g)
    (Scheme.Modules.descent_cover_eq_top g (coversCurve c f hf))
  obtain ⟨e⟩ := descentIsoOfLocal c ε hH0 (u := u) f M₁ M₂ h
  exact ⟨ff.preimageIso e⟩

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
