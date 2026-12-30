/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Explicit Weierstrass equations with the discriminant −20 j-values -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.PuncturedElliptic

variable {K : Type*} [Field K]

/-- The quadratic coefficient of the first equation. -/
def discriminantMinusTwentyCoeff (b : K) : K :=
  (b ^ 2 - 6 * b - 3) / 4

/-- The first equation has a rational two-torsion point at zero. -/
def discriminantMinusTwentySource (b : K) : WeierstrassCurve K :=
  ⟨0, discriminantMinusTwentyCoeff b, 0, b, 0⟩

/-- The equation obtained from the corresponding two-isogeny formula. -/
def discriminantMinusTwentyTarget (b : K) : WeierstrassCurve K :=
  ⟨0, -2 * discriminantMinusTwentyCoeff b, 0, discriminantMinusTwentyCoeff b ^ 2 - 4 * b, 0⟩

/-- The first explicit j-value in terms of the quartic parameter. -/
def discriminantMinusTwentySourceJ (b : K) : K :=
  (-8840 * b ^ 3 + 97240 * b ^ 2 - 97240 * b) / 9 + 4360

variable [CharZero K] {b : K}
  (hb : b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0)

include hb

private theorem discriminantMinusTwenty_parameter_nonzero : b ≠ 0 := by
  intro h
  norm_num [h] at hb

private theorem discriminantMinusTwenty_parameter_ne_one : b - 1 ≠ 0 := by
  intro h
  have h' := sub_eq_zero.mp h
  norm_num [h'] at hb

private theorem discriminantMinusTwenty_parameter_ne_nine : b - 9 ≠ 0 := by
  intro h
  have h' := sub_eq_zero.mp h
  norm_num [h'] at hb

omit hb in
private theorem discriminantMinusTwentySource_delta :
    (discriminantMinusTwentySource b).Δ = b ^ 2 * (b - 9) * (b - 1) ^ 3 := by
  unfold discriminantMinusTwentySource discriminantMinusTwentyCoeff WeierstrassCurve.Δ
    WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  dsimp only
  ring

omit hb in
private theorem discriminantMinusTwentyTarget_delta :
    (discriminantMinusTwentyTarget b).Δ = b * (b - 9) ^ 2 * (b - 1) ^ 6 := by
  unfold discriminantMinusTwentyTarget discriminantMinusTwentyCoeff WeierstrassCurve.Δ
    WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  dsimp only
  ring

theorem discriminantMinusTwentySource_isElliptic :
    (discriminantMinusTwentySource b).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  rw [discriminantMinusTwentySource_delta]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (discriminantMinusTwenty_parameter_nonzero hb))
      (discriminantMinusTwenty_parameter_ne_nine hb))
    (pow_ne_zero 3 (discriminantMinusTwenty_parameter_ne_one hb))

theorem discriminantMinusTwentyTarget_isElliptic :
    (discriminantMinusTwentyTarget b).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  rw [discriminantMinusTwentyTarget_delta]
  exact mul_ne_zero
    (mul_ne_zero (discriminantMinusTwenty_parameter_nonzero hb)
      (pow_ne_zero 2 (discriminantMinusTwenty_parameter_ne_nine hb)))
    (pow_ne_zero 6 (discriminantMinusTwenty_parameter_ne_one hb))

theorem discriminantMinusTwentySource_j :
    letI := discriminantMinusTwentySource_isElliptic hb
    (discriminantMinusTwentySource b).j = discriminantMinusTwentySourceJ b := by
  let : (discriminantMinusTwentySource b).IsElliptic := discriminantMinusTwentySource_isElliptic hb
  have hC : (discriminantMinusTwentySource b).c₄ = 8 * b ^ 3 - 152 * b ^ 2 + 168 * b - 72 := by
    unfold discriminantMinusTwentySource discriminantMinusTwentyCoeff WeierstrassCurve.c₄
      WeierstrassCurve.b₂ WeierstrassCurve.b₄
    dsimp only
    linear_combination hb
  have hD : (discriminantMinusTwentySource b).Δ = -1144 * b ^ 3 - 88 * b ^ 2 + 792 * b - 648 := by
    rw [discriminantMinusTwentySource_delta]
    linear_combination (b ^ 2 + 8 * b + 8) * hb
  rw [WeierstrassCurve.j_eq, ← div_eq_inv_mul,
    div_eq_iff (discriminantMinusTwentySource b).isUnit_Δ.ne_zero, hC, hD]
  unfold discriminantMinusTwentySourceJ
  linear_combination
    (512 * b ^ 5 - 18944 * b ^ 4 + 114688 * b ^ 3 - 371648 * b ^ 2 / 9 -
      265856 * b / 9 + 30272) * hb

theorem discriminantMinusTwentyTarget_j :
    letI := discriminantMinusTwentyTarget_isElliptic hb
    (discriminantMinusTwentyTarget b).j = 1264000 - discriminantMinusTwentySourceJ b := by
  let : (discriminantMinusTwentyTarget b).IsElliptic := discriminantMinusTwentyTarget_isElliptic hb
  have hC : (discriminantMinusTwentyTarget b).c₄ = 8 * b ^ 3 - 152 * b ^ 2 + 408 * b - 72 := by
    unfold discriminantMinusTwentyTarget discriminantMinusTwentyCoeff WeierstrassCurve.c₄
      WeierstrassCurve.b₂ WeierstrassCurve.b₄
    dsimp only
    linear_combination hb
  have hD : (discriminantMinusTwentyTarget b).Δ =
      1313792 * b ^ 3 + 101376 * b ^ 2 - 912384 * b + 746496 := by
    rw [discriminantMinusTwentyTarget_delta]
    linear_combination (b ^ 5 - 4 * b ^ 4 - 58 * b ^ 3 - 1028 * b ^ 2 - 9215 * b - 9216) * hb
  rw [WeierstrassCurve.j_eq, ← div_eq_inv_mul,
    div_eq_iff (discriminantMinusTwentyTarget b).isUnit_Δ.ne_zero, hC, hD]
  unfold discriminantMinusTwentySourceJ
  linear_combination
    (512 * b ^ 5 - 18944 * b ^ 4 + 160768 * b ^ 3 - 11611644928 * b ^ 2 / 9 -
      11708347904 * b - 11608846848) * hb

/-- The two j-invariants are the roots of the discriminant −20 class polynomial. -/
theorem discriminantMinusTwenty_j_classPolynomial :
    letI := discriminantMinusTwentySource_isElliptic hb
    letI := discriminantMinusTwentyTarget_isElliptic hb
    let j₁ := (discriminantMinusTwentySource b).j
    let j₂ := (discriminantMinusTwentyTarget b).j
    j₁ ^ 2 - 1264000 * j₁ - 681472000 = 0 ∧ j₂ ^ 2 - 1264000 * j₂ - 681472000 = 0 := by
  let : (discriminantMinusTwentySource b).IsElliptic := discriminantMinusTwentySource_isElliptic hb
  let : (discriminantMinusTwentyTarget b).IsElliptic := discriminantMinusTwentyTarget_isElliptic hb
  dsimp only
  rw [discriminantMinusTwentySource_j hb, discriminantMinusTwentyTarget_j hb]
  unfold discriminantMinusTwentySourceJ
  constructor <;> linear_combination (78145600 * b ^ 2 - 156291200 * b - 6173502400) / 81 * hb

/-- The two j-invariants add to the coefficient prescribed by the class polynomial. -/
theorem discriminantMinusTwenty_j_sum :
    letI := discriminantMinusTwentySource_isElliptic hb
    letI := discriminantMinusTwentyTarget_isElliptic hb
    (discriminantMinusTwentySource b).j + (discriminantMinusTwentyTarget b).j = 1264000 := by
  let : (discriminantMinusTwentySource b).IsElliptic := discriminantMinusTwentySource_isElliptic hb
  let : (discriminantMinusTwentyTarget b).IsElliptic := discriminantMinusTwentyTarget_isElliptic hb
  rw [discriminantMinusTwentySource_j hb, discriminantMinusTwentyTarget_j hb]
  ring

/-- The discriminant −20 equations have distinct j-invariants. -/
theorem discriminantMinusTwenty_j_ne :
    letI := discriminantMinusTwentySource_isElliptic hb
    letI := discriminantMinusTwentyTarget_isElliptic hb
    (discriminantMinusTwentySource b).j ≠ (discriminantMinusTwentyTarget b).j := by
  let : (discriminantMinusTwentySource b).IsElliptic := discriminantMinusTwentySource_isElliptic hb
  let : (discriminantMinusTwentyTarget b).IsElliptic := discriminantMinusTwentyTarget_isElliptic hb
  intro h
  have hsum := discriminantMinusTwenty_j_sum hb
  have hm : (discriminantMinusTwentySource b).j = 632000 := by
    linear_combination (h + hsum) / 2
  have hp := (discriminantMinusTwenty_j_classPolynomial hb).1
  rw [hm] at hp
  norm_num at hp

omit hb in
/-- A quartic parameter for the two equations exists in a number field. -/
theorem exists_discriminantMinusTwentyNumberField :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (b : K),
      b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0 := by
  let F := AlgebraicClosure ℚ
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) (n := 2) (by decide)
  let a : F := -10 + 8 * i
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 36) (n := 2) (by decide)
  let b : F := (d - a) / 2
  have hq : b ^ 2 + a * b + 9 = 0 := by
    dsimp only [b]
    linear_combination hd / 4
  have hb : b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0 := by
    dsimp only [a] at hq
    linear_combination (b ^ 2 + (-10 - 8 * i) * b + 9) * hq + 64 * b ^ 2 * hi
  let K := IntermediateField.adjoin ℚ ({b} : Set F)
  let bK : K := ⟨b, IntermediateField.subset_adjoin ℚ ({b} : Set F) (Set.mem_singleton b)⟩
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral b)
  let : NumberField K := ⟨⟩
  exact ⟨K, inferInstance, inferInstance, bK, Subtype.ext hb⟩

end AnabelianGeometry.PuncturedElliptic
