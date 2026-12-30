/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# The standard affine cover of projective space

The coordinate basic opens give an ordered affine cover of projective space and affine
pullback covers for affine morphisms into projective space.
-/

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjSpace

section
variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- The actual intersection of the specified projective coordinate charts. -/
abbrev coordinateIntersection (I : Finset (Fin (n + 1))) : (Proj 𝒜).Opens :=
  Proj.basicOpen 𝒜 (∏ j ∈ I, (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R))

theorem coordinateIntersection_mono {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    coordinateIntersection R n J ≤ coordinateIntersection R n I := by
  exact Proj.basicOpen_mono 𝒜 _ _ (Finset.prod_dvd_prod_of_subset I J MvPolynomial.X hIJ)

end

/-- Use the ordering of the coordinates on the Stacks affine cover. -/
def stdCover (R : Type u) [CommRing R] (n : ℕ) :
    Scheme.OrderedAffineCover.{u} (Proj (homogeneousSubmodule (Fin (n + 1)) R)) where
  ι := ULift.{u} (Fin (n + 1))
  U j := Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R) (X j.down)
  isAffineOpen j := Proj.isAffineOpen_basicOpen _ _ (X_mem_one R n j.down) one_pos
  iSup_eq_top := by
    rw [iSup_ulift]
    exact Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top R n

theorem stdCover_U (R : Type u) [CommRing R] (n : ℕ) (j : ULift.{u} (Fin (n + 1))) :
    (stdCover R n).U j = Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R) (X j.down) :=
  rfl

variable {A : Type u} [CommRing A] {n : ℕ}
variable {W : Scheme.{u}}
  (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom ι]

/-- Pull back the standard coordinate cover along an affine morphism to projective space. -/
def stdCoverPullback : Scheme.OrderedAffineCover.{u} W :=
  (stdCover A n).preimage ι

theorem stdCoverPullback_U (j : ULift.{u} (Fin (n + 1))) :
    (stdCoverPullback ι).U j = ι ⁻¹ᵁ (stdCover A n).U j :=
  (stdCover A n).preimage_U ι j

end ProjSpace

end AlgebraicGeometry

end
