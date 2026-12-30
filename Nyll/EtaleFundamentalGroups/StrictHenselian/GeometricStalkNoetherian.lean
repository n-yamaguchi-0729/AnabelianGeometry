/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFlat
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkPuncture
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkStructure
public import StacksFrontier.RingTheory.Henselian.HenselizationMinimalPrimes

/-!
# Noetherianity of the geometric stalk of a local ring

For Stacks, Lemma 15.46.3, the pointed-neighborhood colimit supplies a
local ind-étale algebra. The Stacks ascent theorem handles completion
flatness (see also Tag 06LE) and faithfully flat descent.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace EtaleFundamentalGroups.StrictHenselian

variable {R Ω : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [Field Ω] (φ : R →+* Ω) [IsLocalHom φ]

/-- The actual étale geometric stalk at a closed point of a Noetherian
local ring is Noetherian. The map to its completion is proved faithfully
flat using ind-étaleness of the stalk. -/
theorem geometricStalk_isNoetherianRing :
    IsNoetherianRing (geometricStalk (Spec.map (CommRingCat.ofHom φ))) := by
  let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
  have : IsLocalHom (algebraMap R H) := geometricStalkStructureMap_isLocalHom φ
  exact StacksDraft.isNoetherianRing_of_indEtale (geometricStalk_ind_etale φ)

end EtaleFundamentalGroups.StrictHenselian
