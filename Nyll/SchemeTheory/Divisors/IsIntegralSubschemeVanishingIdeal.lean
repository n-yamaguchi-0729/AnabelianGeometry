/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Properties
import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme

/-!
# The integral subscheme of an irreducible closed set
-/

@[expose] public section

open TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u

/-- An irreducible closed set defines an integral reduced subscheme. -/
theorem isIntegral_subscheme_vanishingIdeal {X : Scheme.{u}}
    (Z : Closeds X) (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (IdealSheafData.vanishingIdeal Z).subscheme := by
  have hclosure : Closeds.closure ({hZ.genericPoint} : Set X) = Z :=
    SetLike.coe_injective (hZ.closure_genericPoint Z.isClosed)
  rw [← hclosure]
  exact IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure hZ.genericPoint

end AlgebraicGeometry.Scheme
