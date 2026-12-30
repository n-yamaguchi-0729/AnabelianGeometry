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

/-! # Explicit equations for the punctured elliptic counterexample -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.PuncturedElliptic

variable {K : Type*} [Field K]

/-- The source of the two maps has the rational 2-torsion coordinate zero. -/
def sourceCurve (b : K) : WeierstrassCurve K := ⟨0, 3 * (b - 1), 0, b, 0⟩

/-- The common target of the rational maps of degrees 2 and 3. -/
def targetCurve (b : K) : WeierstrassCurve K := ⟨0, -6 * (b - 1), 0, 140 * b - 72, 0⟩

/-- The intermediate Weierstrass equation from the degree-three formula. -/
def cubicQuotientCurve (b : K) : WeierstrassCurve K :=
  ⟨0, 3 * (b - 1), 0, 30 - 69 * b, 1538 - 2994 * b⟩

variable [CharZero K] {b : K} (hb : b ^ 2 - 18 * b + 9 = 0)

include hb

theorem parameter_ne_zero : b ≠ 0 := by
  intro h
  norm_num [h] at hb

theorem parameter_ne_one : b ≠ 1 := by
  intro h
  norm_num [h] at hb

private theorem targetCoeff_ne_zero : 140 * b - 72 ≠ 0 := by
  intro h
  have he : b = 18 / 35 := by linear_combination h / 140
  norm_num [he] at hb

theorem sourceCurve_isElliptic : (sourceCurve b).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  have hΔ : (sourceCurve b).Δ = 16 * b ^ 2 * (140 * b - 72) := by
    unfold sourceCurve WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      WeierstrassCurve.b₆ WeierstrassCurve.b₈
    dsimp only
    linear_combination 144 * b ^ 2 * hb
  rw [hΔ]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (parameter_ne_zero hb)))
    (targetCoeff_ne_zero hb)

theorem targetCurve_isElliptic : (targetCurve b).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  have hΔ : (targetCurve b).Δ = 256 * (140 * b - 72) ^ 2 * b := by
    unfold targetCurve WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      WeierstrassCurve.b₆ WeierstrassCurve.b₈
    dsimp only
    linear_combination 576 * (140 * b - 72) ^ 2 * hb
  rw [hΔ]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (targetCoeff_ne_zero hb)))
    (parameter_ne_zero hb)

theorem sourceCurve_j :
    letI := sourceCurve_isElliptic hb
    (sourceCurve b).j = 284544 * b - 143424 := by
  let : (sourceCurve b).IsElliptic := sourceCurve_isElliptic hb
  have hC : (sourceCurve b).c₄ = 2256 * b - 1152 := by
    unfold sourceCurve WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    dsimp only
    linear_combination 144 * hb
  have hD : (sourceCurve b).Δ = 684864 * b - 352512 := by
    unfold sourceCurve WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      WeierstrassCurve.b₆ WeierstrassCurve.b₈
    dsimp only
    linear_combination (144 * b ^ 2 + 2240 * b + 39168) * hb
  rw [WeierstrassCurve.j_eq, ← div_eq_inv_mul,
    div_eq_iff (sourceCurve b).isUnit_Δ.ne_zero, hC, hD]
  linear_combination (11481993216 * b - 5787500544) * hb

theorem targetCurve_j :
    letI := targetCurve_isElliptic hb
    (targetCurve b).j = 4978368 - 284544 * b := by
  let : (targetCurve b).IsElliptic := targetCurve_isElliptic hb
  have hC : (targetCurve b).c₄ = 2496 * b - 1152 := by
    unfold targetCurve WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    dsimp only
    linear_combination 576 * hb
  have hD : (targetCurve b).Δ = 1488973824 * b - 766402560 := by
    unfold targetCurve WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      WeierstrassCurve.b₆ WeierstrassCurve.b₈
    dsimp only
    linear_combination (11289600 * b ^ 2 - 6594560 * b + 88141824) * hb
  rw [WeierstrassCurve.j_eq, ← div_eq_inv_mul,
    div_eq_iff (targetCurve b).isUnit_Δ.ne_zero, hC, hD]
  linear_combination (15550119936 * b + 423936938999808) * hb

/-- The two elliptic equations have different j-invariants. -/
theorem sourceCurve_j_ne_targetCurve_j :
    letI := sourceCurve_isElliptic hb
    letI := targetCurve_isElliptic hb
    (sourceCurve b).j ≠ (targetCurve b).j := by
  intro he
  rw [sourceCurve_j hb, targetCurve_j hb] at he
  have h : b = 9 := by linear_combination he / 569088
  norm_num [h] at hb

/-- No change of variables identifies the two elliptic equations over any
extension of the common coefficient field. -/
theorem sourceCurve_not_variableChange_targetCurve
    {L : Type*} [Field L] [Algebra K L] (v : WeierstrassCurve.VariableChange L) :
    v • (sourceCurve b).baseChange L ≠ (targetCurve b).baseChange L := by
  let : (sourceCurve b).IsElliptic := sourceCurve_isElliptic hb
  let : (targetCurve b).IsElliptic := targetCurve_isElliptic hb
  intro h
  let f := algebraMap K L
  change v • (sourceCurve b).map f = (targetCurve b).map f at h
  have hJ : ((sourceCurve b).map f).j = ((targetCurve b).map f).j := by
    calc
      _ = (v • (sourceCurve b).map f).j :=
        (WeierstrassCurve.variableChange_j ((sourceCurve b).map f) v).symm
      _ = _ := by simp_rw [h]
  rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j] at hJ
  exact sourceCurve_j_ne_targetCurve_j hb ((algebraMap K L).injective hJ)

omit hb in
/-- The parameters of the two maps belong to one explicit finite extension
of the rational numbers. -/
theorem exists_numberField_with_quadratic_elliptic_parameters :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (b e : K),
      b ^ 2 - 18 * b + 9 = 0 ∧ e ^ 2 = -6 := by
  let F := AlgebraicClosure ℚ
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : F) (n := 2) (by decide)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-6 : F) (n := 2) (by decide)
  let K := IntermediateField.adjoin ℚ ({u, v} : Set F)
  let u' : K := ⟨u, IntermediateField.subset_adjoin ℚ ({u, v} : Set F) (Set.mem_insert u {v})⟩
  let v' : K := ⟨v, IntermediateField.subset_adjoin ℚ ({u, v} : Set F)
    (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral u) (Algebra.IsIntegral.isIntegral v)
  let : NumberField K := ⟨⟩
  refine ⟨K, inferInstance, inferInstance, 9 + 6 * u', v', ?_, ?_⟩
  · apply Subtype.ext
    change (9 + 6 * u) ^ 2 - 18 * (9 + 6 * u) + 9 = 0
    linear_combination 36 * hu
  · exact Subtype.ext hv

end AnabelianGeometry.PuncturedElliptic
