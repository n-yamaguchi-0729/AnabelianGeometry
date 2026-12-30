/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Sites.ConstantRepresentable
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Small
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Finding a pointed étale neighborhood in a covering sieve
-/

@[expose] public section

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite

namespace EtaleCohomology

/-- Every point has a neighborhood belonging to a covering sieve of the small étale site. -/
lemma exists_etale_neighborhood_in_sieve {X : Scheme.{u}} {W : X.Etale}
    (S : Sieve W) (hS : S ∈ X.smallEtaleTopology W) (x : W.left) :
    ∃ (Y : X.Etale) (g : Y ⟶ W) (y : Y.left), S g ∧ g.left y = x := by
  have h : S ∈ (X.smallPretopology (P := show MorphismProperty Scheme.{u} from @Etale)
      (Q := show MorphismProperty Scheme.{u} from @Etale)).toGrothendieck W := by
    rw [← Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X (le_refl _)]
    exact hS
  obtain ⟨Y, g, y, hg, _, hy⟩ := (Scheme.mem_toGrothendieck_smallPretopology
    (P := show MorphismProperty Scheme.{u} from @Etale)
    (Q := show MorphismProperty Scheme.{u} from @Etale) W S).mp h x
  exact ⟨Y, g, y, hg, hy⟩

end EtaleCohomology
