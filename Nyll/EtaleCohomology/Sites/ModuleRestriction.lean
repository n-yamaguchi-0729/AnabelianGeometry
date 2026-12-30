/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
public import Nyll.EtaleCohomology.Sites.EtaleRestriction
public import Nyll.EtaleCohomology.Sites.SheafFunctors
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# Restriction of module sheaves along an étale morphism
-/

@[expose] public section

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory

namespace EtaleCohomology

variable {U X : Scheme.{u}} (f : U ⟶ X) [Etale f] (R : Type u) [CommRing R]

/-- Module inverse image along an étale morphism is ordinary presheaf restriction. -/
def etalePullbackRestrictionIso :
    etalePullback f R ≅ etaleRestriction f (ModuleCat.{u} R) :=
  (etalePullbackPushforwardAdjunction f R).leftAdjointUniq
    (etaleRestrictionPushforwardAdjunction f (ModuleCat.{u} R))

end EtaleCohomology
