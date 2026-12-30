/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.RingTheory.Adjoin.FG
public import Nyll.SchemeTheory.Descent.SubalgebraStages
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
public import StacksFrontier.AlgebraicGeometry.QuasiCompactColimit.Pointwise

public import Mathlib.CategoryTheory.Category.Preorder

/-! # Limits over exhaustive systems of coefficient rings

Restrict the diagram of all subalgebras along an order map. Only the
colimit proof needs exhaustivity. Its universal property gives the
limit of spectra and persists under the indicated base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SubalgebraStages

universe u

variable {A₀ A : Type u} [CommRing A₀] [CommRing A] [Algebra A₀ A]

variable {ι : Type u} [Preorder ι] (S : ι →o Subalgebra A₀ A)

variable [IsDirected ι (· ≤ ·)] [Nonempty ι] (cover : ∀ a : A, ∃ i, a ∈ S i)

/-- The Stacks injective colimit criterion applies because the inclusions
are jointly surjective. -/
noncomputable def ringColimit : IsColimit (ringCocone S) :=
  Stacks.QuasiCompactColimit.isColimitOfInjective (ringCocone S)
    (fun a => ⟨(cover a).choose, (⟨a, (cover a).choose_spec⟩ : S (cover a).choose), rfl⟩)
    (fun _ _ _ h => Subtype.ext h)

/-- The spectrum of the filtered union is the limit of stage spectra. -/
noncomputable def spectrumLimit : IsLimit (specCone S) :=
  isLimitOfPreserves Scheme.Spec (ringColimit S cover).op

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀))

include cover in
/-- The pullback cone is limiting by the cartesian comparison of
connected diagrams. -/
theorem nonempty_isLimit_cone : Nonempty (IsLimit (cone S f)) := by
  have : IsConnected ιᵒᵖ := IsCofiltered.isConnected _
  let projection : diagram S f ⟶ specDiagram S :=
    { app := fun i => pullback.snd f (specHom S i.unop)
      naturality := fun _ _ h => diagram_map_snd S f h }
  exact ⟨isLimitOfIsPullbackOfIsConnected projection (cone S f) (specCone S)
    { hom := pullback.snd f specHomTop
      w := fun i => (cone_π_app_snd S f i).symm }
    (fun i => isPullback_leg S f i.unop) (spectrumLimit S cover)⟩

end AlgebraicGeometry.SubalgebraStages
