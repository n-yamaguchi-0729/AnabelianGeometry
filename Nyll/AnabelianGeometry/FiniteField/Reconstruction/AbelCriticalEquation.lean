/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGaussSection
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaFiber

/-! # The two-point critical equation on the regular theta locus -/

@[expose] public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
  {A B W : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- The critical equation in the two Gauss lines. The plus sign comes
from the opposite signs of Q in the two theta parameters. -/
def IsCriticalPair (A B W : Divisor K F) (P Q : Place K F) : Prop :=
  ∃ α β : LSpace W, IsGaussSection (A - pt[P] - pt[Q]) α ∧
    IsGaussSection (B - pt[P] + pt[Q]) β ∧
    evalAtPoint W P α * evalAtPoint W Q β + evalAtPoint W Q α * evalAtPoint W P β = 0

/-- Switching the coordinates and complementing the second theta
class preserves the critical equation. -/
theorem IsCriticalPair.swap {P Q : Place K F} (h : IsCriticalPair A B W P Q) :
    IsCriticalPair A (W - B) W Q P := by
  obtain ⟨α, β, hα, hβ, he⟩ := h
  refine ⟨α, β, ?_, ?_, (add_comm _ _).trans he⟩
  · rw [sub_right_comm A]
    exact hα
  · rw [show W - B - pt[Q] + pt[P] = W - (B - pt[P] + pt[Q]) by abel]
    exact hβ.canonical_sub

variable [Algebra.EssFiniteType K F]

/-- The equation can be checked on any representatives of the two
Gauss lines. -/
theorem isCriticalPair_iff {P Q : Place K F} (hw : IsCanonicalClass W)
    (hx : IsThetaStar (A - pt[P] - pt[Q])) (hy : IsThetaStar (B - pt[P] + pt[Q]))
    {α β : LSpace W} (hα : IsGaussSection (A - pt[P] - pt[Q]) α)
    (hβ : IsGaussSection (B - pt[P] + pt[Q]) β) :
    IsCriticalPair A B W P Q ↔
      evalAtPoint W P α * evalAtPoint W Q β + evalAtPoint W Q α * evalAtPoint W P β = 0 := by
  refine ⟨?_, fun he => ⟨α, β, hα, hβ, he⟩⟩
  rintro ⟨α', β', hα', hβ', he⟩
  obtain ⟨c, -, hc⟩ := hα'.proportional P hw hx hα
  obtain ⟨d, -, hd⟩ := hβ'.proportional P hw hy hβ
  rw [← hc, ← hd]
  simp only [map_smul, smul_eq_mul]
  rw [mul_mul_mul_comm c _ d, mul_mul_mul_comm c _ d, ← mul_add, he, mul_zero]

/-- On the open set of four nonvanishing evaluations the critical
equation states that the two evaluation ratios are opposite. -/
theorem isCriticalPair_iff_opposite_ratio {P Q : Place K F} (hw : IsCanonicalClass W)
    (hx : IsThetaStar (A - pt[P] - pt[Q])) (hy : IsThetaStar (B - pt[P] + pt[Q]))
    {α β : LSpace W} (hα : IsGaussSection (A - pt[P] - pt[Q]) α)
    (hβ : IsGaussSection (B - pt[P] + pt[Q]) β)
    (ha : evalAtPoint W Q α ≠ 0) (hb : evalAtPoint W Q β ≠ 0) :
    IsCriticalPair A B W P Q ↔
      evalAtPoint W P α / evalAtPoint W Q α =
        -(evalAtPoint W P β / evalAtPoint W Q β) := by
  rw [isCriticalPair_iff hw hx hy hα hβ, ← neg_div, div_eq_div_iff ha hb,
    neg_mul, mul_comm (evalAtPoint W P β), eq_neg_iff_add_eq_zero]

end AlgebraicCurve.Divisor
