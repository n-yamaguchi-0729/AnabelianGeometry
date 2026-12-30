/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensFinsetSubsetEllSubSumSingleEqZero

/-! Selecting distinct points leaving a one-dimensional space. -/

public section

namespace AlgebraicCurve.RROpens

universe u v w

theorem exists_injective_ell_sub_sum_single_eq_one_of_le_card
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    {Kc : Divisor K F} {g : ℕ}
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g)
    {r : ℕ} (hgr : 2 * g ≤ r + 1)
    (S : Finset (Place K F)) (hS : ∀ v ∈ S, v.deg = 1) (hcard : r + 1 ≤ S.card)
    (D : Divisor K F) (hdeg : Divisor.degree D = r) :
    ∃ f : Fin (r - g) → Place K F, Function.Injective f ∧ (∀ j, f j ∈ S) ∧
      ell (D - ∑ j : Fin (r - g), Finsupp.single (f j) 1) = 1 := by
  classical
  have dim := ell_of_canonical_formula hRR D (by omega)
  obtain ⟨T, sub, card, drop⟩ := select_independent_points S hS D (by omega) (r - g) (by omega)
  let f := (T.equivFinOfCardEq card).symm
  refine ⟨fun j => f j, Subtype.val_injective.comp f.injective, fun j => sub (f j).property, ?_⟩
  have reindex := f.sum_comp (fun p => Finsupp.single (p : Place K F) (1 : ℤ))
  rw [reindex, Finset.sum_coe_sort T (fun p => Finsupp.single p (1 : ℤ))]
  omega

end AlgebraicCurve.RROpens
