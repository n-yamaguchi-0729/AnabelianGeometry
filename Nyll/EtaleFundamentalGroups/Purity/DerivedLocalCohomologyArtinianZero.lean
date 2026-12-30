/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.DerivedLocalCohomologyDegreeZeroModule
public import Nyll.EtaleFundamentalGroups.Purity.DerivedLocalCohomologyModule
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Noetherian.Basic
import StacksFrontier.RingTheory.Dualizing.MaximalIdealPowerTorsion
import StacksFrontier.RingTheory.Ideal.AssociatedPrime.MaximalPowerTorsion

/-!
# Finite length in degree zero

Degree-zero local cohomology embeds in the maximal-ideal-power torsion
of its finite coefficient module, which has finite length. This gives
the base case of the Artinianness induction.
-/

@[expose] public section

namespace EtaleFundamentalGroups

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Degree-zero local cohomology of a finite module over a Noetherian
local ring has finite length. -/
theorem isFiniteLength_derivedLocalCohomologyModule_maximalIdeal_zero
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    IsFiniteLength R
      (derivedLocalCohomologyModule (IsLocalRing.maximalIdeal R) M 0) := by
  let I := IsLocalRing.maximalIdeal R
  let e := derivedLocalCohomologyZeroToModule I M
  let f := e.codRestrict (Ideal.primaryComponent M I) fun z =>
    Stacks.mem_primaryComponent_iff.mpr
      ((mem_range_derivedLocalCohomologyZeroToModule_iff I M (e z)).mp
        (LinearMap.mem_range_self e z))
  apply IsFiniteLength.of_injective (f := f)
    (Dualizing.isFiniteLength_maximalIdealPowerTorsion.{u, u} R M)
  intro z w h
  exact derivedLocalCohomologyZeroToModule_injective I M (congrArg Subtype.val h)

end EtaleFundamentalGroups
