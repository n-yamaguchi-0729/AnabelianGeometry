/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelResidueSumPair

/-! # Matching a single prescribed principal coefficient by Riemann–Roch -/

public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [IsAlgClosed K]
  [Algebra.EssFiniteType K F] {W : Divisor K F} {w : Place K F → K}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- Sections with simple poles annihilate all canonical evaluations for
the weighted pairing. Apply the residue identity to their products. -/
theorem ResidueWeights.evaluation_zero (hr : ResidueWeights W w) (hw : IsCanonicalClass W)
    (s : Finset (Place K F)) (f : LSpace (simpleBound s)) (α : LSpace W) :
    (∑ P ∈ s, w P * evalAtPoint (simpleBound s) P f * evalAtPoint W P α) = 0 := by
  have h := hr.sum_zero hw s
    ⟨α.val * f.val, mul_mem_lSpace_add α.property f.property⟩
  rw [residueSum_apply] at h
  refine Eq.trans (Finset.sum_congr rfl fun P _ => ?_) h
  rw [evalAtPoint_mul_add, mul_assoc, mul_comm (evalAtPoint (simpleBound s) P f)]

/-- If allowing an extra simple pole does not add a new section, the
dual system supplies a form separating that point from the other poles. -/
private theorem canonical_separator [DecidableEq (Place K F)] (hw : IsCanonicalClass W)
    {s : Finset (Place K F)} {P : Place K F} (hp : P ∉ s)
    (hl : ell (simpleBound (insert P s)) ≤ ell (simpleBound s)) :
    ∃ α : LSpace W, evalAtPoint W P α = 1 ∧ ∀ Q ∈ s, evalAtPoint W Q α = 0 := by
  have h₁ := hw.riemannRoch P (simpleBound s)
  have h₂ := hw.riemannRoch P (simpleBound (insert P s))
  rw [simpleBound_insert hp] at hl h₂
  rw [← sub_sub, map_add, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, mul_one] at h₂
  obtain ⟨a, ha⟩ := exists_evalAtPoint_one_of_drop (W - simpleBound s) P (by omega)
  let α : LSpace W :=
    ⟨a.val, lSpace_mono (sub_le_self _ (simpleBound_nonneg s)) a.property⟩
  refine ⟨α, ?_, fun Q hQ => ?_⟩
  · rw [← ha]
    refine evalAtPoint_eq_of_coeff ?_ α.property a.property rfl
    rw [sub_apply, simpleBound_zero hp, sub_zero]
  · rw [evalAtPoint_zero_iff]
    exact lSpace_mono (sub_le_sub_left (point_le_simpleBound hQ) W) a.property

/-- A vector orthogonal to all canonical evaluations can be matched at
any one of the indicated poles. If the point adds no sections, its
prescribed coefficient must be zero. -/
theorem exists_single_pole_match [DecidableEq (Place K F)] (hw : IsCanonicalClass W)
    (hn : ∀ P, w P ≠ 0) {s : Finset (Place K F)} {P : Place K F} (hp : P ∉ s)
    (u : Place K F → K)
    (hu : ∀ α : LSpace W, (∑ R ∈ insert P s, w R * u R * evalAtPoint W R α) = 0) :
    ∃ b : LSpace (simpleBound (insert P s)), evalAtPoint _ P b = u P := by
  rcases lt_or_ge (ell (simpleBound s)) (ell (simpleBound (insert P s))) with hd | hd
  · obtain ⟨b, hb⟩ := exists_evalAtPoint_one_of_drop (simpleBound (insert P s)) P (by
      rw [simpleBound_insert hp, add_sub_cancel_right]
      rwa [simpleBound_insert hp] at hd)
    refine ⟨u P • b, ?_⟩
    rw [map_smul, hb, smul_eq_mul, mul_one]
  obtain ⟨α, hP, hQ⟩ := canonical_separator hw hp hd
  have h := hu α
  rw [Finset.sum_insert hp, hP, mul_one,
    Finset.sum_eq_zero (fun Q hq => by rw [hQ Q hq, mul_zero]), add_zero] at h
  refine ⟨0, ?_⟩
  rw [map_zero, (mul_eq_zero.mp h).resolve_left (hn P)]

end AlgebraicCurve.Divisor
