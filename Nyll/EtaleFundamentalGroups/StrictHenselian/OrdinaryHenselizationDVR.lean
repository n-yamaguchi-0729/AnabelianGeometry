/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.OrdinaryHenselization
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkDVR

/-! # The ordinary henselization of a DVR is a DVR -/

@[expose] public section

noncomputable section

open IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- The ordinary henselization of a normal local domain is a domain. -/
instance ordinaryHenselization_isDomain (A : Type u)
    [CommRing A] [IsLocalRing A] [IsDomain A] [IsIntegrallyClosed A] :
    IsDomain (ordinaryHenselization A) :=
  geometricStalk_isDomain_of_normal (residue A)

variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

/-- The native ordinary henselization of a DVR is a DVR. -/
instance ordinaryHenselization_isDiscreteValuationRing :
    IsDiscreteValuationRing (ordinaryHenselization A) :=
  geometricStalk_isDiscreteValuationRing (residue A)

end EtaleFundamentalGroups.StrictHenselian
