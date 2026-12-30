/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Fibers.SchemeFibreEndo
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseMorphism

/-! # Fibrewise flatness of an endomorphism over the base -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The endomorphism on the slice fibre and the map of fibres of the composite
both exhibit the pullback of `h`. Transport flatness along their comparison
isomorphism and apply the fibrewise criterion (Stacks, Tag 039E). -/
theorem flat_of_locallyOfFinitePresentation_of_forall_flat_schemeFibreEndo
    {S X : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (h : X ⟶ X) (hh : h ≫ f = f)
    (hfib : ∀ s : S, Flat (schemeFibreEndo f h hh s)) :
    Flat h := by
  have : Flat (h ≫ f) := hh.symm ▸ (inferInstance : Flat f)
  have : LocallyOfFinitePresentation (h ≫ f) :=
    hh.symm ▸ (inferInstance : LocallyOfFinitePresentation f)
  apply Stacks.Flatness.flat_of_flat_fiberHom h f
  intro s
  have a := Stacks.Flatness.isPullback_fiberHom h f s
  have b := isPullback_schemeFibreEndo f h hh s
  rw [← IsPullback.isoIsPullback_hom_fst _ _ a b]
  exact Flat.comp (IsPullback.isoIsPullback _ _ a b).hom _ (hg := hfib s)

end AlgebraicGeometry
