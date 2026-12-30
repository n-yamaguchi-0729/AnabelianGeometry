/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF

/-! Selecting independent points by successive dimension drops. -/

public section

namespace AlgebraicCurve.RROpens

universe u v w

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]

omit [IsCurveOver K F] in
theorem degree_points (S : Finset (Place K F)) (rational : ∀ p ∈ S, p.deg = 1) :
    Divisor.degree (∑ p ∈ S, Finsupp.single p (1 : ℤ)) = S.card := by
  rw [map_sum]
  have each (p) (hp : p ∈ S) : Divisor.degree (Finsupp.single p (1 : ℤ)) = 1 := by
    rw [Divisor.degree_single, rational p hp, Nat.cast_one, mul_one]
  rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- If simultaneous vanishing forces the zero section, some evaluation is nonzero. -/
private theorem select_point (S : Finset (Place K F)) (rational : ∀ p ∈ S, p.deg = 1)
    (D : Divisor K F) (many : D.degree < S.card) (pos : 0 < ell D) :
    ∃ p ∈ S, ell (D - Finsupp.single p 1) + 1 = ell D := by
  classical
  have : Module.Finite K ↥(LSpace D) := Module.finite_of_finrank_pos pos
  have someSection : LSpace D ≠ ⊥ := by
    intro eq
    rw [ell, eq, finrank_bot] at pos
    omega
  obtain ⟨f, hf, nz⟩ := (Submodule.ne_bot_iff _).mp someSection
  have cannot : f ∉ LSpace (D - ∑ p ∈ S, Finsupp.single p 1) := by
    have neg : Divisor.degree (D - ∑ p ∈ S, Finsupp.single p 1) < 0 := by
      rw [map_sub, degree_points S rational]
      omega
    rw [lSpace_eq_bot_of_degree_neg neg,
      Submodule.mem_bot]
    exact nz
  by_contra! none
  apply cannot
  refine mem_lSpace_iff_ord.mpr (.inr (fun p => ?_))
  rw [sub_apply, sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq]
  by_cases hp : p ∈ S
  · rw [ite_eq_left hp]
    have weak : LSpace (D - Finsupp.single p 1) ≤ LSpace D :=
      lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))
    have same : LSpace (D - Finsupp.single p 1) = LSpace D := by
      apply Submodule.eq_of_le_of_finrank_eq weak
      change ell (D - Finsupp.single p 1) = ell D
      have upper : ell (D - Finsupp.single p 1) ≤ ell D := Submodule.finrank_mono weak
      have lower := ell_le_ell_sub_single_add_deg D p
      rw [rational p hp] at lower
      have := none p hp
      omega
    have tighter : f ∈ LSpace (D - Finsupp.single p 1) := same.symm ▸ hf
    simpa only [sub_apply, Finsupp.single_eq_same] using
      (mem_lSpace_iff_ord.mp tighter).resolve_left nz p
  · rw [ite_eq_right hp, sub_zero]
    exact (mem_lSpace_iff_ord.mp hf).resolve_left nz p

theorem select_independent_points (S : Finset (Place K F)) (rational : ∀ p ∈ S, p.deg = 1)
    (D : Divisor K F) (many : D.degree < S.card) (n : ℕ) (hn : n ≤ ell D) :
    ∃ T : Finset (Place K F), T ⊆ S ∧ T.card = n ∧
      ell (D - ∑ p ∈ T, Finsupp.single p 1) + n = ell D := by
  classical
  induction n generalizing D S with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, rfl, ?_⟩
    rw [Finset.sum_empty, sub_zero, add_zero]
  | succ n ih =>
    obtain ⟨p, hp, drop⟩ := select_point S rational D many (by omega)
    have enough : (D - Finsupp.single p 1).degree < ((S.erase p).card : ℤ) := by
      rw [map_sub, Divisor.degree_single, rational p hp, Nat.cast_one, mul_one,
        Finset.card_erase_of_mem hp]
      omega
    obtain ⟨T, sub, card, eq⟩ := ih (S := S.erase p) (D := D - Finsupp.single p 1)
      (rational := fun q hq => rational q (Finset.mem_erase.mp hq).2)
      (many := enough) (hn := by omega)
    have out : p ∉ T := fun h => Finset.notMem_erase p S (sub h)
    refine ⟨insert p T, fun q hq => (Finset.mem_insert.mp hq).elim
      (fun eq => eq.symm ▸ hp) (fun h => (Finset.mem_erase.mp (sub h)).2), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem out, card]
    · rw [Finset.sum_insert out, ← sub_sub, ← add_assoc, eq, drop]

end

theorem exists_finset_subset_ell_sub_sum_single_eq_zero
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    [IsCurveOver K F] (Kc : Divisor K F) (g : ℕ)
    (_hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g)
    (G : Divisor K F) (S : Set (Place K F)) (hS : S.Infinite) :
    ∃ T : Finset (Place K F), (↑T : Set (Place K F)) ⊆ S ∧ T.card = ell G ∧
      ell (G - ∑ v ∈ T, Finsupp.single v 1) = 0 := by
  obtain ⟨U, sub, card⟩ := hS.exists_subset_card_eq (G.degree.toNat + 1)
  obtain ⟨T, inc, size, drop⟩ := select_independent_points U
    (fun p _ => IsCurveOver.deg_eq_one_of_isAlgClosed p) G (by omega) (ell G) le_rfl
  exact ⟨T, fun _ h => sub (inc h), size, by omega⟩

end AlgebraicCurve.RROpens
