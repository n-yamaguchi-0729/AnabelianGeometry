/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAlternativeCoordinates

/-! # Recovering the omitted source points in a cyclic comparison -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {k m : ℕ}
  {X : Fin 3 → Divisor K F} {P : Fin 3 → Place K F}
  {i b : Fin 3} {o : Omission k} {u t t' : BlockCoordinates k → Place K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)
local notation "cl" => (QuotientAddGroup.mk' (principal (K := K) (F := F)))

private theorem mainClass_as_translate (m : ℕ) (X : Fin 3 → Divisor K F)
    (P Q : Fin 3 → Place K F) (t : BlockCoordinates k → Place K F)
    (Y : BlockCells k → Place K F) (j : Fin 3) :
    mainClass m (mainOutput m X P t) Q Y j =
      (X j + pt[P j] - pt[P (j + 1)] - pt[Q j] + pt[Q (j + 1)] -
        m • auxiliarySum Y j) + m • auxiliarySum (auxiliaryPoint t) j := by
  unfold mainClass mainOutput
  abel

/-- The output and the entire competing array determine the multiple
of the total auxiliary divisor class in each main row. -/
theorem Comparison.auxiliary_multiple (h : Comparison m X P i b o u t)
    (h' : Comparison m X P i b o u t') (j : Fin 3) :
    m • cl (auxiliarySum (auxiliaryPoint t) j) =
      m • cl (auxiliarySum (auxiliaryPoint t') j) := by
  have hc {v} (hv : Comparison m X P i b o u v) :
      cl (alternativeDivisor i b o u j) =
        cl (mainClass m (mainOutput m X P v) (alternativePoint i b o u)
          (auxiliaryPoint u) j) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hv.2.2.1 j)
  have he := (hc h).symm.trans (hc h')
  rw [mainClass_as_translate, mainClass_as_translate, map_add, map_add,
    map_nsmul, map_nsmul] at he
  exact add_left_cancel he

/-- Once the other cells are fixed, the multiple of the block sum is fixed. -/
theorem Comparison.block_multiple (h : Comparison m X P i b o u t)
    (h' : Comparison m X P i b o u t')
    (he : ∀ d, ¬ Reserved i b d → cellTuple t d = cellTuple t' d) (j : Fin 3) :
    m • cl (tupleDivisor (blockPoints t i b j)) =
      m • cl (tupleDivisor (blockPoints t' i b j)) := by
  rw [← sub_eq_zero, ← nsmul_sub, ← map_sub, ← auxiliarySum_sub_of_agree he,
    map_sub, nsmul_sub, h.auxiliary_multiple h', sub_self]

variable [IsAlgClosed K] [IsCurveOver K F]

theorem degree_cellShift (P Q Z Y : Place K F) : degree (cellShift P Q Z Y) = 0 := by
  simp only [cellShift, map_sub, map_add, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    sub_self, zero_add]

variable [Algebra.EssFiniteType K F]

/-- Once its distinguished point is fixed, a reserved cell has only
finitely many possible fillings. -/
theorem finite_retained (p : Place K F) (hk : k + 2 = genusFF K F)
    (P Q Z : Place K F) (v : Fin (k + 2) → Place K F) (a : Fin (k + 1)) :
    {s : Fin (k + 2) → Place K F | s 0 = Z ∧ Retained P Q s v a}.Finite := by
  by_cases hpr : IsPrincipal (cellShift P Q Z (v 0))
  · refine Set.finite_empty.subset ?_
    rintro s ⟨rfl, hn, -⟩
    exact (hn hpr).elim
  have hg := eventually_not_onTheta_translated_tuple p hk (degree_cellShift P Q Z (v 0)) hpr
  have hf := finite_exceptionalCoordinate hg a (Fin.tail v)
  refine (hf.image (fun z => Fin.cons Z z)).subset ?_
  rintro s ⟨hz, -, hs, he⟩
  rw [hz] at hs
  refine ⟨Fin.tail s, ⟨hs, fun j hj => he j hj⟩, ?_⟩
  rw [← hz]
  exact Fin.cons_self_tail s

end AlgebraicCurve.Divisor.ThetaCycle
