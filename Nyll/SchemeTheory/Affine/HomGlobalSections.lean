/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Morphisms between affine schemes from global sections

The fully faithful global-sections functor identifies affine-scheme morphisms
with ring homomorphisms in the opposite direction.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Global sections identify morphisms between affine schemes with maps of their section rings. -/
theorem Scheme.Hom.appTop_bijective_of_isAffine
      {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] :
    Function.Bijective (fun (f : X ⟶ Y) ↦ f.appTop) := by
  constructor
  · intro f g hfg
    have hMaps : AffineScheme.Γ.map (AffineScheme.ofHom f).op =
        AffineScheme.Γ.map (AffineScheme.ofHom g).op := hfg
    exact congrArg
      (fun k : Opposite.op (AffineScheme.of Y) ⟶ Opposite.op (AffineScheme.of X) ↦
        AffineScheme.forgetToScheme.map k.unop)
      (AffineScheme.Γ.map_injective hMaps)
  · intro φ
    obtain ⟨g, hg⟩ := AffineScheme.Γ.map_surjective
      (X := Opposite.op (AffineScheme.of Y)) (Y := Opposite.op (AffineScheme.of X)) φ
    exact ⟨AffineScheme.forgetToScheme.map g.unop, hg⟩

end AlgebraicGeometry
