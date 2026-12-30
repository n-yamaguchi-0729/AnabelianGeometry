/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.Etale
public import Nyll.EtaleCohomology.Classical.ModuleCohomology
public import Nyll.EtaleCohomology.Classical.PullbackCohomology
public import Nyll.EtaleCohomology.Sites.ConstantPullback
public import Nyll.SchemeTheory.Morphisms.FrobeniusBaseChange

/-!
# Pullback of constant module coefficients on classical étale cohomology
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace EtaleCohomology

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (R : Type u) [CommRing R]

/-- The actual pullback on classical cohomology with a constant module as
coefficients, using the canonical inverse-image comparison of constant sheaves. -/
def etaleConstantCohomologyPullbackMap (M : ModuleCat.{u} R) (n : ℕ) :
    etaleCohomology Y R ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) n
      →ₗ[R]
    etaleCohomology X R ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M) n :=
  (Classical.cohomologyMap.{u + 1, u, u, u, u} ((etalePullbackConstantIso f R).hom.app M) n).comp
    (etaleCohomologyPullbackMap f R
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) n)

end EtaleCohomology
