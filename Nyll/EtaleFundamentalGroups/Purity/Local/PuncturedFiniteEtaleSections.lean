/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.Local.RegularLocalPrimePair
public import Nyll.SchemeTheory.Affine.PrimePairHartogs
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.LocalGeometry.PuncturedSpectrum
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.RingHom.Flat
import Nyll.EtaleFundamentalGroups.Purity.Local.DepthTwoSections
import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebra
import StacksFrontier.RingTheory.RegularLocalRing.DepthBound

/-!
# Global sections of punctured finite étale covers

On a finite étale scheme over a regular local ring of dimension at least
two, restriction to the inverse image of the puncture preserves all global
sections. Stacks Tag 00NQ gives the depth bound for the finite-flat
Hartogs theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry IsLocalRing

namespace EtaleFundamentalGroups

universe u

/-- Hartogs extension for the actual punctured open of a finite étale cover. -/
theorem restrict_punctured_finiteEtale_bijective
    (R : Type u) [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (hdim : 2 ≤ ringKrullDim R)
    {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) [IsFiniteEtale p] :
    Function.Bijective (X.presheaf.map
      (homOfLE (show p ⁻¹ᵁ Scheme.puncturedSpectrumOpen R ≤ ⊤ from le_top)).op) := by
  apply restrict_punctured_finiteFlat_bijective_of_two_le_depth R _ p
  rw [Module.localDepth_eq_depth]
  exact IsRegularLocalRing.two_le_depth_of_two_le_ringKrullDim R hdim

/-- The punctured inclusion induces an isomorphism on its actual global
section objects, including the open-subscheme restriction identification. -/
theorem isIso_punctured_finiteEtale_inclusion_appTop
    (R : Type u) [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (hdim : 2 ≤ ringKrullDim R)
    {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) [IsFiniteEtale p] :
    IsIso (p ⁻¹ᵁ Scheme.puncturedSpectrumOpen R).ι.appTop := by
  apply isIso_punctured_finiteFlat_inclusion_appTop_of_two_le_depth R _ p
  rw [Module.localDepth_eq_depth]
  exact IsRegularLocalRing.two_le_depth_of_two_le_ringKrullDim R hdim

end EtaleFundamentalGroups
