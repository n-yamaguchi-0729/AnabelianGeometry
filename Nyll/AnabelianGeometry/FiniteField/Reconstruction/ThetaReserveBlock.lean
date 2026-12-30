/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaRegularSource

/-! # Choosing a block of nonprincipal shifts away from one specified cell -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
  {k : ℕ}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

private theorem nonprincipal_cellShift {P Q Z : Place K F} (Y : Place K F)
    (hp : P ≠ Q) (hz : Z ≠ Q) (he : ell (pt[P] + pt[Z]) = 1) :
    ¬ IsPrincipal (cellShift P Q Z Y) := by
  intro h
  have hm : pt[Q] + pt[Y] ∈ completeLinearSystem (pt[P] + pt[Z]) := by
    refine ⟨add_nonneg (Finsupp.single_nonneg.mpr zero_le_one)
      (Finsupp.single_nonneg.mpr zero_le_one), ?_⟩
    rw [show pt[Q] + pt[Y] - (pt[P] + pt[Z]) = -cellShift P Q Z Y by
      unfold cellShift
      abel]
    exact mem_principal.mp (principal.neg_mem (mem_principal.mpr h))
  have hs := mem_own_completeLinearSystem (D := pt[P] + pt[Z])
    (add_nonneg (Finsupp.single_nonneg.mpr zero_le_one) (Finsupp.single_nonneg.mpr zero_le_one))
  have heq := ((ell_eq_one_iff_unique_representative P _).mp he).unique hm hs
  have hle : pt[Q] ≤ pt[P] + pt[Z] :=
    (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)).trans_eq heq
  have hq := hle Q
  rw [Finsupp.single_eq_same, add_apply, Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_of_ne hz.symm] at hq
  omega

/-- For a changed main point, at most one cell can have a principal shift.
Thus one of the three blocks avoids it as well as any specified bad cell. -/
theorem RegularSource.exists_reserved {P Q : Fin 3 → Place K F}
    {t : BlockCoordinates k → Place K F} (ht : RegularSource P t)
    {i : Fin 3} (hi : P i ≠ Q i) (Y : BlockCells k → Place K F) (d₀ : BlockCells k) :
    ∃ b : Fin 3, ¬ Reserved i b d₀ ∧ ∀ d, Reserved i b d →
      ¬ IsPrincipal (cellShift (P d.1) (Q d.1) (auxiliaryPoint t d) (Y d)) := by
  have hex : ∃ c, ∀ d, auxiliaryPoint t d = Q i → d = c := by
    by_cases h : ∃ c, auxiliaryPoint t c = Q i
    · obtain ⟨c, hc⟩ := h
      exact ⟨c, fun _ hd => ht.2.2.1 (hd.trans hc.symm)⟩
    · exact ⟨d₀, fun d hd => (h ⟨d, hd⟩).elim⟩
  obtain ⟨c, hc⟩ := hex
  let block (d : BlockCells k) := ((finProdFinEquiv : Fin 3 × Fin (k + 2) ≃ _).symm d.2.2).1
  have hthree : ∀ a a' : Fin 3, ∃ b : Fin 3, a ≠ b ∧ a' ≠ b := by decide
  obtain ⟨b, hb, hb'⟩ := hthree (block d₀) (block c)
  refine ⟨b, fun h => hb h.2, fun d h => ?_⟩
  refine nonprincipal_cellShift (Y d) ?_ ?_ (ht.2.2.2 d)
  · rwa [h.1]
  · rw [h.1]
    intro he
    have heq := hc d he
    subst d
    exact hb' h.2

end AlgebraicCurve.Divisor.ThetaCycle
