/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAlternativeTransverse
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaFixedMain

/-! # A transverse fiber through any specified noncritical configuration -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {k m : ℕ}
  [IsAlgClosed K] [IsCurveOver K F]
  {X : Fin 3 → Divisor K F} {P : Fin 3 → Place K F} {W : Divisor K F}

/-- The transversality criterion includes membership in the support. -/
theorem Transverse.mem_support {n : ℕ} {A : Fin 3 → Divisor K F}
    {C : Cells n → Divisor K F} {Z : Cells n → Place K F}
    (h : Transverse m W A C P Z) : (P, Z) ∈ support m A C := by
  have aux {D : Divisor K F} (hd : ReducedStar D) : OnTheta D :=
    ⟨hd.1.1, Nat.zero_lt_one.trans_eq hd.1.2.symm⟩
  exact ⟨fun j => aux (h.1 j), fun d => aux (h.2.2 d).1⟩

variable [Algebra.EssFiniteType K F]

/-- For general auxiliary entries every point of the fiber is transverse,
including all solutions with some main coordinate changed. -/
theorem eventually_transverseFiber (hw : IsCanonicalClass W) (hk : k + 2 = genusFF K F)
    (hm : m ≠ 0) (hx : ∀ j, ReducedStar (X j)) (hn : ¬ IsCriticalCycle W X P)
    (ha : AvoidsTheta m X) :
    ∀ᶠ t : BlockCoordinates k → Place K F in indexedCofinite _,
      TransverseFiber m W (mainOutput m X P t) (cellOutput P t) := by
  filter_upwards [eventually_regular_source P hk,
    eventually_fixed_main_unique ha P (k + 1) (3 * (k + 2)),
    eventually_all_comparisons_regular (P 0) hw hk hm X P] with t ht he hr
  have h := prescribed_transverse m hk W X P hx hn ht.1
  refine ⟨⟨(P, auxiliaryPoint t), h.mem_support⟩, fun Q Y hs => ?_⟩
  by_cases hq : P = Q
  · subst Q
    rw [he ht.1 Y hs]
    exact h
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
    exact alternative_transverse hk hw ht hs hi hr

/-- Existence form with exactly three blocks of genus many replicates
per auxiliary row and the prescribed main representatives. -/
theorem exists_transverseFiber (hw : IsCanonicalClass W) (hg : 2 ≤ genusFF K F)
    (hm : m ≠ 0) (hx : ∀ j, ReducedStar (X j)) (hn : ¬ IsCriticalCycle W X P)
    (ha : AvoidsTheta m X) :
    ∃ (A : Fin 3 → Divisor K F) (C : Cells (3 * genusFF K F) → Divisor K F)
      (Z : Cells (3 * genusFF K F) → Place K F),
      TransverseFiber m W A C ∧ (P, Z) ∈ support m A C ∧ mainClass m A P Z = X := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places (P 0)
  obtain ⟨k, hk⟩ : ∃ k, k + 2 = genusFF K F := ⟨genusFF K F - 2, by omega⟩
  obtain ⟨t, ht, hf⟩ := ((eventually_regular_source P hk).and
    (eventually_transverseFiber hw hk hm hx hn ha)).exists
  rw [← hk]
  exact ⟨_, _, auxiliaryPoint t, hf,
    (prescribed_transverse m hk W X P hx hn ht.1).mem_support, mainClass_mainOutput m X P t⟩

end AlgebraicCurve.Divisor.ThetaCycle
