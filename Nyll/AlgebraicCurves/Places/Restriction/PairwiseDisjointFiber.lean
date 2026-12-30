/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
NYLL credit covers local additions and compilation.
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Place pairwise Disjoint fiber
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_pairwiseDisjoint_fiber

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.pairwiseDisjoint_fiber {K F F' : Type*} [Field K] [Field F]
  [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral
  F F'] [HasPrincipalDivisors K F'] (s : Finset (Place K F)) : Set.PairwiseDisjoint (s : Set (Place
  K F)) (fun v : Place K F => v.fiber F') := by
  have hfiber : (fun v : Place K F => (v.fiber F' : Set (Place K F'))) =
      (fun v => (fun w : Place K F' => w.restrict F) ⁻¹' {v}) := by
    funext v
    apply Set.ext
    intro w
    change w ∈ v.fiber F' ↔ w.restrict F = v
    exact Place.mem_fiber
  apply Finset.pairwiseDisjoint_coe.mp
  rw [hfiber]
  exact Set.pairwiseDisjoint_fiber (fun w : Place K F' => w.restrict F) s
end AlgebraicCurves.Places.Proofs.Place_pairwiseDisjoint_fiber
end ProofImplementation
