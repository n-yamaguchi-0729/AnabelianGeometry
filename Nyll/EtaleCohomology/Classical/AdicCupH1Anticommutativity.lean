/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.Adic
public import Nyll.EtaleCohomology.Classical.AdicCup
public import Nyll.EtaleCohomology.Classical.CupH1Anticommutativity
public import Nyll.EtaleCohomology.Classical.FiniteLevelCup
public import Nyll.EtaleCohomology.Classical.RationalAdicCup
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Anticommutativity and alternating cup on original adic cohomology

The proved native degree-one sign passes through the original finite
coefficient comparison, the original integral compatible families, and
the original rational scalar extension. Rational degree-one self-cup
vanishes because two is invertible in the original rational coefficient
field, including when the prime is two.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry
open scoped TensorProduct

namespace EtaleCohomology.Classical

variable (X : Scheme.{u}) (ℓ : ℕ)

/-- The actual finite-level cup anticommutes in bidegree `(1,1)` at
every original coefficient level. -/
theorem finiteLevelCup_anticomm_one (n : ℕ)
    (x y : finiteLevelCohomology X ℓ n 1) :
    finiteLevelCup X ℓ n 1 1 2 rfl x y = -finiteLevelCup X ℓ n 1 1 2 rfl y x := by
  rw [finiteLevelCup_apply, finiteLevelCup_apply,
    etaleCohomologyCup_anticomm_one, map_neg]

variable [Fact ℓ.Prime]

/-- The actual original integral adic cup anticommutes in degree one. -/
theorem ellAdicCup_anticomm_one (x y : ellAdicCohomology X ℓ 1) :
    ellAdicCup X ℓ 1 1 2 rfl x y = -ellAdicCup X ℓ 1 1 2 rfl y x := by
  apply ellAdicCohomology_ext X ℓ 2
  intro n
  exact finiteLevelCup_anticomm_one X ℓ n (x.val n) (y.val n)

end EtaleCohomology.Classical
