/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Forget.FiniteLimits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Finite coproducts of finite étale schemes

This file proves the finite-coproduct part of Stacks Project, Tag `0BNA`,
directly for the canonical forgetful functor from finite étale schemes.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.FiniteEtale

variable (X : Scheme.{u})

/-- The canonical forgetful functor from finite étale schemes over `X` to
schemes over `X` preserves finite coproducts. -/
instance forgetPreservesFiniteCoproducts :
    PreservesFiniteCoproducts (forget X) := by
  let : PreservesFiniteColimits (finiteEtaleOverForgetOver X) :=
    preservesFiniteColimits_finiteEtaleOverForgetOver X
  let : PreservesFiniteColimits (forget X) :=
    comp_preservesFiniteColimits (equivStacks X).functor (finiteEtaleOverForgetOver X)
  infer_instance

/-- Forgetting a finite étale scheme all the way to schemes preserves finite
coproducts. -/
instance forgetCompOverForgetPreservesFiniteCoproducts :
    PreservesFiniteCoproducts (forget X ⋙ CategoryTheory.Over.forget X) :=
  inferInstance

end AlgebraicGeometry.FiniteEtale
