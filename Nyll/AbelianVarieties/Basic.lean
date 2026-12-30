/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic

/-! # Smooth proper families admitting a group law -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace GoodReductionJacobian

/-- Geometric hypotheses on a family before any group law has been specified. -/
structure SmoothProperConnectedFamily {X S : Scheme.{u}} (f : X ⟶ S) : Prop where
  /-- The family is smooth. -/
  smooth : Smooth f
  /-- The family is proper. -/
  proper : IsProper f
  /-- Each fibre is connected. -/
  connectedFibres : ∀ s : S, _root_.IsConnected (f ⁻¹' {s})

/-- Properties of a family underlying an abelian scheme. -/
structure AbelianSchemePropertyBundle (R : Type u) [CommRing R] {A : Scheme.{u}}
    (f : A ⟶ Spec (.of R)) : Prop extends SmoothProperConnectedFamily f where
  /-- The family admits a relative group law. -/
  hasGroupLaw : Nonempty (RelativeGroupLaw R f)

theorem SmoothProperConnectedFamily.withLaw {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (.of R)} (family : SmoothProperConnectedFamily f) (G : RelativeGroupLaw R f) :
    AbelianSchemePropertyBundle R f :=
  ⟨family, ⟨G⟩⟩

end GoodReductionJacobian
