/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicCupPullback
public import Nyll.EtaleCohomology.Classical.AdicPullback
public import Nyll.EtaleCohomology.Classical.ExternalCupPullbackComposition
public import Nyll.EtaleCohomology.Classical.RationalAdic
public import Nyll.EtaleCohomology.Classical.RationalAdicCup
public import Nyll.EtaleCohomology.Classical.RationalKunnethMap
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Pullback and the diagonal for the actual rational external cup

Pullback of the external product is the cup of pullback by the two actual
composite projections. In particular the original diagonal recovers cup
on the original rational adic cohomology. The same identity holds for the
actual Künneth component and full direct-sum map.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits
open scoped DirectSum TensorProduct

namespace EtaleCohomology.Classical

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- Pulling back the actual external cup computes the cup of the two
original composite-projection pullbacks. -/
theorem rationalEllAdicExternalCup_pullback {T : Scheme.{u}}
    (j : T ⟶ pullback f g) (a b c : ℕ) (h : a + b = c)
    (x : rationalEllAdicCohomology ℓ X a) (y : rationalEllAdicCohomology ℓ Y b) :
    rationalEllAdicCohomologyPullback ℓ j c
        (rationalEllAdicExternalCup ℓ f g a b c h x y) =
      rationalEllAdicCup T ℓ a b c h
        (rationalEllAdicCohomologyPullback ℓ (j ≫ pullback.fst f g) a x)
        (rationalEllAdicCohomologyPullback ℓ (j ≫ pullback.snd f g) b y) := by
  rw [rationalEllAdicExternalCup_apply, rationalEllAdicCohomologyPullback_cup]
  exact congrArg₂ (fun v w => rationalEllAdicCup T ℓ a b c h v w)
    (LinearMap.congr_fun
      (rationalEllAdicCohomologyPullback_comp j (pullback.fst f g) ℓ a) x).symm
    (LinearMap.congr_fun
      (rationalEllAdicCohomologyPullback_comp j (pullback.snd f g) ℓ b) y).symm

end EtaleCohomology.Classical
