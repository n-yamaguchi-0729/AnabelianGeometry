/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalEquation

/-! # Effective representatives in a critical theta fibre -/

@[expose] public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- A pair of effective representatives and the two marked points of the critical fibre. -/
def CriticalData (W x y : Divisor K F) (P Q : Place K F) : Prop :=
  let A := x + pt[P] + pt[Q]
  let B := y + pt[P] - pt[Q]
  0 ≤ x ∧ 0 ≤ y ∧ IsThetaStar x ∧ IsThetaStar y ∧ P ≠ Q ∧
    IsBasePointFreePencil A ∧ OutsideTheta B ∧ IsCriticalPair A B W P Q

/-- Equality of the two output classes, allowing the representatives to vary. -/
def SameClasses (x y : Divisor K F) (P Q : Place K F)
    (x' y' : Divisor K F) (P' Q' : Place K F) : Prop :=
  IsPrincipal (x + pt[P] + pt[Q] - (x' + pt[P'] + pt[Q'])) ∧
    IsPrincipal (y + pt[P] - pt[Q] - (y' + pt[P'] - pt[Q']))

variable {W x y : Divisor K F} {P Q : Place K F}

theorem CriticalData.mem_thetaFiber (h : CriticalData W x y P Q) :
    (P, Q) ∈ thetaFiber (x + pt[P] + pt[Q]) (y + pt[P] - pt[Q]) := by
  obtain ⟨_, _, hx, hy, _⟩ := h
  change 0 < ell (x + pt[P] + pt[Q] - pt[P] - pt[Q]) ∧
    0 < ell (y + pt[P] - pt[Q] - pt[P] + pt[Q])
  rw [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right,
    sub_right_comm, add_sub_cancel_right, sub_add_cancel, hx.2, hy.2]
  exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

end AlgebraicCurve.Divisor
