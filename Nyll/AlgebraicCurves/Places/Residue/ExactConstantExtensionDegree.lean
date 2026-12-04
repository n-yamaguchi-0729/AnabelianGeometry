/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Residue.ConstantResidueDegree

/-! # Residue degree after extending constants by the place degree -/

@[expose] public section

namespace AlgebraicCurve.Place

variable {k C K L : Type*} [Field k] [Finite k] [Field C] [Field K] [Field L]
  [Algebra k C] [Algebra k K] [Algebra k L] [Algebra C L] [Algebra K L]
  [IsScalarTower k C L] [IsScalarTower k K L]
  [FiniteDimensional k C] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsCurveOver k K]

/-- Extending constants by exactly the original residue degree makes the
actual residue extension degree one. This preserves the actual restricted
place and requires no cancellation in an Artin target group. -/
theorem inertiaDeg_eq_one_of_constantExtension_degree_eq
    (hgen : Algebra.adjoin K (Set.range (algebraMap C L)) = ⊤)
    (W : Place C L)
    (hdegree : Module.finrank k C = ((W.forgetConstants (K := k)).restrict K).deg) :
    (W.forgetConstants (K := k)).inertiaDeg K = 1 := by
  rw [inertiaDeg_forgetConstants_eq_div_gcd hgen W, ← hdegree, Nat.gcd_self,
    Nat.div_self (Module.finrank_pos (R := k) (M := C))]

end AlgebraicCurve.Place
