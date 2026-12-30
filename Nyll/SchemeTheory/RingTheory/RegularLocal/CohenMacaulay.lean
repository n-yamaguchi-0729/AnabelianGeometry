/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebra

/-! # Dimension and depth at the closed point -/

@[expose] public section

namespace IsLocalRing

/-- Record dimension and maximal-ideal depth using Stacks depth. -/
def IsCohenMacaulayOfDim (R : Type*) [CommRing R] [IsLocalRing R] (d : ℕ) : Prop :=
  ringKrullDim R = d ∧ Module.depth R (maximalIdeal R) R = d

namespace IsCohenMacaulayOfDim

variable {R : Type*} [CommRing R] [IsLocalRing R] {d : ℕ}

/-- Recover the criterion stated in terms of weakly regular lists. -/
theorem iff_localDepth : IsCohenMacaulayOfDim R d ↔
    ringKrullDim R = d ∧ Module.localDepth R R = d := by
  unfold IsCohenMacaulayOfDim
  rw [Module.localDepth_eq_depth]

lemma ringKrullDim_eq (h : IsCohenMacaulayOfDim R d) : ringKrullDim R = d :=
  (iff_localDepth.mp h).1

lemma depth_eq (h : IsCohenMacaulayOfDim R d) : Module.localDepth R R = d :=
  (iff_localDepth.mp h).2

end IsCohenMacaulayOfDim

end IsLocalRing
