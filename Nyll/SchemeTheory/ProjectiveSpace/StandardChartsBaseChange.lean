/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic

/-!
# Coordinate opens under projective-space base change

The inverse image of a coordinate basic open under the base-change map of projective
spaces is the corresponding coordinate basic open over the new ring.
-/

open Stacks.AlgebraicGeometry.ProjPolyChart (coeffGradedHom_apply)

@[expose] public section

namespace AlgebraicGeometry.ProjSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem map_preimage_basicOpen_X (R A : Type u) [CommRing R]
    [CommRing A] [Algebra R A] (n : ℕ) (j : Fin (n + 1)) :
    ProjSpace.map R A n ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X j)
      = Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j) := by
  rw [ProjSpace.map, Proj.map_preimage_basicOpen, coeffGradedHom_apply, MvPolynomial.map_X]

end AlgebraicGeometry.ProjSpace
