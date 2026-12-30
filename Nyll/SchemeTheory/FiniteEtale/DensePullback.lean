/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.Basic

/-!
# Faithful pullback along a dominant morphism

Stacks Tag 0BQE supplies faithfulness on the intersection of the finite
and étale morphism properties. Changing the predicate on either side
preserves faithfulness.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.FiniteEtale

/-- Pullback of finite étale schemes along any dominant morphism is faithful. -/
@[stacks 0BQE]
lemma pullback_faithful_of_isDominant {T S : Scheme.{u}} (j : T ⟶ S) [IsDominant j] :
    (FiniteEtale.pullback j).Faithful := by
  have : (finiteEtaleBaseChange j).Faithful :=
    faithful_finiteEtaleBaseChange_of_isDominant j
  change ((equivStacks S).functor ⋙ finiteEtaleBaseChange j ⋙ (equivStacks T).inverse).Faithful
  infer_instance

end AlgebraicGeometry.FiniteEtale
