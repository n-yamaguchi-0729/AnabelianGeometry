/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.WeakApproximation

/-!
# Place exists forall ord eq finset

Weak approximation constructs a nonzero function with prescribed integer orders at a finite set of
places.
-/

@[expose] public section

open AlgebraicCurve in
/-- Translate each centre by an element of the prescribed size before approximating. -/
theorem _root_.AlgebraicCurve.Place.exists_forall_adicValuation_sub_eq {K F : Type*} [Field K]
  [Field F] [Algebra K F]
    (T : Finset (AlgebraicCurve.Place K F)) (β : AlgebraicCurve.Place K F → F)
    (n : AlgebraicCurve.Place K F → ℤ) :
    ∃ f : F, ∀ v ∈ T, v.adicValuation (f - β v) = WithZero.exp (n v) := by
  classical
  have radius (v : T) : ∃ y : F, v.val.adicValuation y = WithZero.exp (n v.val) :=
    v.val.heightOneSpectrum.valuation_surjective F _
  choose b size using radius
  have nonzero (v : T) : b v ≠ 0 := fun hz =>
    WithZero.exp_ne_zero ((size v).symm.trans (by rw [hz, map_zero]))
  let D (v : T) : ValuationTheory.DiscreteValuationField.DVF F :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      valuation := v.val.adicValuation
      instRankOneDiscrete := v.val.adicValuation_isRankOneDiscrete }
  have hD : Pairwise (fun v w : T => ¬ (D v).valuation.IsEquiv (D w).valuation) := by
    intro v w hne he
    apply hne
    apply Subtype.ext
    apply AlgebraicCurve.Place.ext
    have h := (Valuation.isEquiv_iff_valuationSubring (D v).valuation (D w).valuation).1 he
    change v.val.adicValuation.valuationSubring = w.val.adicValuation.valuationSubring at h
    simpa only [AlgebraicCurve.Place.adicValuation_valuationSubring] using h
  obtain ⟨f, near⟩ := ValuationTheory.DiscreteValuationField.DVF.exists_forall_valuation_sub_lt
    D hD (fun v => β v.val + b v) b nonzero
  refine ⟨f, fun w hw => ?_⟩
  let v : T := ⟨w, hw⟩
  have small : w.adicValuation (f - (β w + b v)) < w.adicValuation (b v) := near v
  rw [← sub_sub] at small
  have eq := w.adicValuation.map_add_eq_of_lt_right small
  rw [sub_add_cancel] at eq
  exact eq.trans (size v)

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_exists_forall_ord_eq_finset


noncomputable section

open IsDedekindDomain WithZero IsLocalRing

namespace AlgebraicCurve
open _root_.AlgebraicCurve
open _root_.AlgebraicCurve

namespace WC1bSolAW

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem exists_forall_ord_eq_finset (S : Finset (Place K F)) (n : Place K F → ℤ) :
    ∃ g : F, g ≠ 0 ∧ ∀ v ∈ S, v.ord g = n v := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨1, one_ne_zero, fun v hv => (Finset.notMem_empty v hv).elim⟩
  obtain ⟨g, values⟩ := Place.exists_forall_adicValuation_sub_eq S (fun _ => 0) (fun v => -n v)
  simp only [sub_zero] at values
  obtain ⟨v, hv⟩ := hS
  refine ⟨g, fun zero => ?_, fun w hw => w.ord_of_valuation (values w hw)⟩
  exact WithZero.exp_ne_zero ((values v hv).symm.trans (by rw [zero, map_zero]))

theorem exists_separating (v : Place K F) (S : Finset (Place K F)) :
    ∃ t : F, t ≠ 0 ∧ 0 < v.ord t ∧ ∀ w ∈ S, w ≠ v → w.ord t < 0 := by
  classical
  let n : Place K F → ℤ := fun w => if w = v then 1 else -1
  obtain ⟨t, ht0, ht⟩ := exists_forall_ord_eq_finset (insert v S) n
  have hv : v.ord t = 1 := by
    simpa only [n, ite_eq_left rfl] using ht v (Finset.mem_insert_self v S)
  refine ⟨t, ht0, hv.symm ▸ Int.zero_lt_one, fun w hw hwv => ?_⟩
  have hneg : w.ord t = -1 := by
    simpa only [n, ite_eq_right hwv] using ht w (Finset.mem_insert_of_mem hw)
  rw [hneg]
  omega

theorem exists_ord_pos_ord_neg_of_ne {v w : Place K F} (hvw : v ≠ w) :
    ∃ z : F, z ≠ 0 ∧ 0 < v.ord z ∧ w.ord z < 0 := by
  classical
  obtain ⟨t, ht0, hv, hw⟩ := exists_separating v {w}
  exact ⟨t, ht0, hv, hw w (Finset.mem_singleton_self w) hvw.symm⟩

theorem ord_neg_impl (v : Place K F) (f : F) : v.ord (-f) = v.ord f :=
  congrArg (fun γ => -(WithZero.log γ)) (v.adicValuation.map_neg f)

theorem add_ne_zero_of_ord_lt (v : Place K F) {f g : F} (hlt : v.ord f < v.ord g) :
    f + g ≠ 0 := by
  intro hzero
  exact hlt.ne ((congrArg v.ord (eq_neg_of_add_eq_zero_left hzero)).trans (ord_neg_impl v g))

theorem ord_add_eq_of_ord_lt (v : Place K F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (hlt : v.ord f < v.ord g) : v.ord (f + g) = v.ord f := by
  have hval : v.adicValuation g < v.adicValuation f := by
    rw [v.adicValuation_eq_exp_neg_ord hg, v.adicValuation_eq_exp_neg_ord hf, WithZero.exp_lt_exp]
    exact neg_lt_neg hlt
  exact congrArg (fun γ => -(WithZero.log γ)) (v.adicValuation.map_add_eq_of_lt_left hval)

theorem ord_lt_zero_of_notMem (v : Place K F) {f : F} (hf : f ≠ 0) (h : f ∉ v.toValuationSubring) :
    v.ord f < 0 := by
  have hval : 1 < v.adicValuation f :=
    lt_of_not_ge fun hle => h (v.mem_iff_adicValuation_le_one.mpr hle)
  rwa [v.adicValuation_eq_exp_neg_ord hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos] at hval

theorem exists_mem_notMem_of_ne {v w : Place K F} (hvw : v ≠ w) :
    ∃ x : F, x ≠ 0 ∧ x ∈ v.toValuationSubring ∧ x ∉ w.toValuationSubring := by
  obtain ⟨t, ht0, hv, hw⟩ := exists_ord_pos_ord_neg_of_ne hvw
  exact ⟨t, ht0, v.mem_of_ord_nonneg ht0 hv.le, fun h => (not_lt_of_ge (w.ord_nonneg_of_mem h)) hw⟩

theorem ord_finsetSum_gt {ι : Type*} (v : Place K F) (s : Finset ι) (g : ι → F) (m : ℤ) :
    (∀ i ∈ s, g i ≠ 0 ∧ m < v.ord (g i)) →
      s.sum g = 0 ∨ (s.sum g ≠ 0 ∧ m < v.ord (s.sum g)) := by
  intro h
  rcases eq_or_ne (s.sum g) 0 with hz | hz
  · exact Or.inl hz
  refine Or.inr ⟨hz, ?_⟩
  have hval : v.adicValuation (s.sum g) < WithZero.exp (-m) := by
    refine v.adicValuation.map_sum_lt WithZero.exp_ne_zero fun j hj => ?_
    obtain ⟨hg0, hgm⟩ := h j hj
    rw [v.adicValuation_eq_exp_neg_ord hg0, WithZero.exp_lt_exp]
    exact neg_lt_neg hgm
  rwa [v.adicValuation_eq_exp_neg_ord hz, WithZero.exp_lt_exp, neg_lt_neg_iff] at hval

end WC1bSolAW

end AlgebraicCurve

open _root_.AlgebraicCurve
  _root_.AlgebraicCurves.Places.Proofs.Place_exists_forall_ord_eq_finset.AlgebraicCurve in
theorem _root_.AlgebraicCurve.Place.exists_forall_ord_eq_finset {K F : Type*} [Field K]
  [Field F] [Algebra K F] (S : Finset (AlgebraicCurve.Place K F)) (n :
  AlgebraicCurve.Place K F → ℤ) :
    ∃ g : F, g ≠ 0 ∧ ∀ v ∈ S, v.ord g = n v :=
  AlgebraicCurve.WC1bSolAW.exists_forall_ord_eq_finset S n

end
end AlgebraicCurves.Places.Proofs.Place_exists_forall_ord_eq_finset
end ProofImplementation
