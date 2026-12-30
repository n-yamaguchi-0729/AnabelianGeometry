/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ZariskiRestrictionSheaf

/-!
# Restriction of étale sheaves with arbitrary coefficients to the Zariski site
-/

@[expose] public section

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace EtaleCohomology

variable (X : Scheme.{u})

variable (A : Type v) [Category.{w} A]

/-- Restriction of the actual étale presheaf along open immersions, with its
sheaf condition supplied by continuity of the constructed inclusion. -/
def etaleZariskiRestriction :
    Sheaf X.smallEtaleTopology A ⥤ Sheaf (Opens.grothendieckTopology X) A :=
  (opensToEtale X).sheafPushforwardContinuous A
    (Opens.grothendieckTopology X) X.smallEtaleTopology

end EtaleCohomology
