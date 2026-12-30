/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.FlatLocusOpenness
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Flat.Localization

/-!
# The open flat locus of a locally finite type scheme morphism

Over a locally Noetherian target, Stacks Tag 0255 gives the open locus of
points where the stalk map is flat.

In particular, flatness at a supplied point constructs an actual open
neighborhood on which the original morphism is flat.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- The open subscheme where the original stalk maps are flat. -/
def Scheme.Hom.flatLocus (f : X ⟶ Y)
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] : X.Opens :=
  ⟨{x : X | (f.stalkMap x).hom.Flat}, isOpen_setOf_isFlatAt_of_isLocallyNoetherian f⟩

/-- Flatness of the original stalk is equivalent to existence of a flat
open neighborhood, under the same finite type hypotheses. -/
theorem exists_flat_open_iff_flat_stalkMap (f : X ⟶ Y)
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] (x : X) :
    (∃ W : X.Opens, x ∈ W ∧ Flat (W.ι ≫ f)) ↔ (f.stalkMap x).hom.Flat := by
  constructor
  · rintro ⟨W, hx, hW⟩
    let w : W.toScheme := ⟨x, hx⟩
    have heq : ((W.ι ≫ f).stalkMap w).hom =
        (W.ι.stalkMap w).hom.comp (f.stalkMap (W.ι w)).hom :=
      congrArg (fun a : Y.presheaf.stalk (f (W.ι w)) ⟶
        W.toScheme.presheaf.stalk w => a.hom) (Scheme.Hom.stalkMap_comp W.ι f w)
    have hc : ((W.ι.stalkMap w).hom.comp (f.stalkMap (W.ι w)).hom).Flat :=
      heq ▸ Flat.stalkMap (W.ι ≫ f) w
    have : IsIso (W.ι.stalkMap w) := inferInstance
    exact (RingHom.Flat.respectsIso.cancel_right_isIso
      (f.stalkMap (W.ι w)) (W.ι.stalkMap w)).mp hc
  · exact fun hx => ⟨f.flatLocus, hx, flat_of_subset_setOf_isFlatAt f f.flatLocus le_rfl⟩

end AlgebraicGeometry
