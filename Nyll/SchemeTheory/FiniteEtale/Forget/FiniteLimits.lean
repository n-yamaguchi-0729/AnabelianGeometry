/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Exactness of the finite étale forgetful functor

This file records the limit-preservation part of Stacks Project, Tag `0BNA`,
directly for the canonical forgetful functor from finite étale schemes.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.FiniteEtale

variable (X : Scheme.{u})

/-- The canonical forgetful functor from finite étale schemes over `X` to
schemes over `X` preserves finite limits. -/
instance forgetPreservesFiniteLimits :
    PreservesFiniteLimits (forget X) := by
  let : PreservesFiniteLimits (finiteEtaleOverForgetOver X) :=
    preservesFiniteLimits_finiteEtaleOverForgetOver X
  exact comp_preservesFiniteLimits (equivStacks X).functor (finiteEtaleOverForgetOver X)

/-- Forgetting a finite étale scheme all the way to schemes preserves
pullbacks. -/
instance forgetCompOverForgetPreservesPullbacks :
    PreservesLimitsOfShape WalkingCospan
      (forget X ⋙ CategoryTheory.Over.forget X) :=
  inferInstance

/-- Forgetting a finite étale scheme all the way to schemes preserves
equalizers. -/
instance forgetCompOverForgetPreservesEqualizers :
    PreservesLimitsOfShape WalkingParallelPair
      (forget X ⋙ CategoryTheory.Over.forget X) :=
  inferInstance

end AlgebraicGeometry.FiniteEtale
