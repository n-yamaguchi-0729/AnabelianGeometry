/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenusOneDoublePencil
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilFiniteValues

/-!
# The fibers of a split double pencil in genus one

A point of the curve determines the other point in the same fiber
through the degree-one class residual to it, including repeated fibers.
-/

public section

namespace AlgebraicCurve.DoublePencil

open Divisor

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {x : F} {p q v w : Place K F} {a : K}

omit [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F] in
private theorem positive_pair {p q u : Place K F} (h : 0 < pair p q u) :
    u = p ∨ u = q := by
  by_cases hp : u = p
  · exact Or.inl hp
  right
  by_contra hq
  rw [pair, add_apply, Finsupp.single_eq_of_ne hp, Finsupp.single_eq_of_ne hq,
    add_zero] at h
  exact lt_irrefl _ h

omit [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F] in
private theorem ord_pos_of_value (h : SplitPoles x p q) (hv : v.HasValue x a) :
    0 < v.ord (x - algebraMap K F a) :=
  ((v.hasValue_iff_mem_and_eq_or_ord_sub_pos x a).mp hv).2.resolve_left
    (fun he => h.transcendental (he.symm ▸ isAlgebraic_algebraMap a))

theorem SplitPoles.fiber_orders (h : SplitPoles x p q) (hg : genusFF K F = 1)
    (hv : v.HasValue x a) (hw : IsPrincipal (pair v w - pair p q)) (u : Place K F) :
    u.ord (x - algebraMap K F a) = pair v w u - pair p q u := by
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  have hn : x - algebraMap K F a ≠ 0 :=
    sub_ne_zero.mpr fun he => h.transcendental (he.symm ▸ isAlgebraic_algebraMap a)
  obtain ⟨A, hA, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) _ hn
  have hm : algebraMap K F a ∈ LSpace (pair p q) :=
    lSpace_mono (pair_nonneg p q) (algebraMap_mem_lSpace_zero _)
  have hb := (mem_lSpace_iff_ord.mp ((LSpace (pair p q)).sub_mem h.mem hm)).resolve_left hn
  have he : pair p q + A ∈ completeLinearSystem (pair p q) := by
    constructor
    · intro s
      change 0 ≤ (pair p q + A) s
      rw [add_apply, hA]
      have := hb s
      omega
    · rw [add_sub_cancel_left]
      exact ⟨_, hn, hA⟩
  have hv' : Finsupp.single v 1 ≤ pair p q + A := by
    intro s
    by_cases hs : s = v
    · subst s
      rw [Finsupp.single_eq_same, add_apply, hA]
      have hd : 0 ≤ pair p q v := pair_nonneg p q v
      have := ord_pos_of_value h hv
      omega
    · rw [Finsupp.single_eq_of_ne hs]
      exact he.1 s
  have hs : 0 ≤ Finsupp.single v (1 : ℤ) := Finsupp.single_nonneg.mpr zero_le_one
  have ht : Finsupp.single v 1 ≤ pair v w :=
    le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)
  have hu := (ell_sub_eq_one_iff_unique_containing v _ _ hs).mp (ell_pair_sub_point hg p q v)
  have hz : pair p q + A = pair v w := hu.unique ⟨he, hv'⟩ ⟨⟨pair_nonneg v w, hw⟩, ht⟩
  rw [← hA, ← hz, add_apply, add_sub_cancel_left]

/-- The residual point has the same value, including the case of a pole. -/
theorem SplitPoles.same_of_partner (h : SplitPoles x p q) (hg : genusFF K F = 1)
    (hw : IsPrincipal (pair v w - pair p q)) : Place.SamePencilFiber x v w := by
  by_cases hv : v.ord x < 0
  · have hp : 0 < pair p q v := by rw [h.2]; omega
    have hu := existsUnique_partner hg p q v
    rcases positive_pair hp with he | he
    · subst v
      have ht : w = q := hu.unique hw (by rw [sub_self]; exact mem_principal.mp (zero_mem _))
      subst w
      exact Or.inr ⟨hv, by rw [h.right]; decide⟩
    · subst v
      have ht : w = p := hu.unique hw (by
        rw [pair_comm q p, sub_self]
        exact mem_principal.mp (zero_mem _))
      subst w
      exact Or.inr ⟨hv, by rw [h.left]; decide⟩
  obtain ⟨a, ha, _⟩ := v.exists_hasValue_of_surjective
    (v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed _))
    (v.mem_toValuationSubring_of_ord_nonneg (le_of_not_gt hv))
  refine Or.inl ⟨a, ha, ?_⟩
  rw [Place.hasValue_iff_vanishesAt_sub, Place.vanishesAt_iff, h.fiber_orders hg ha hw]
  right
  have hpq : 0 < pair v w w := by
    have hn : 0 ≤ Finsupp.single v (1 : ℤ) w :=
      (Finsupp.single_nonneg.mpr zero_le_one : 0 ≤ Finsupp.single v (1 : ℤ)) w
    rw [pair, add_apply, Finsupp.single_eq_same]
    omega
  have hn : 0 ≤ w.ord x := by
    by_contra! he
    have hf := h.fiber_orders hg ha hw w
    rw [Place.ord_sub_scalar_of_pole he, h.2] at hf
    omega
  rw [h.2]
  omega

/-- Distinct points in one fiber represent the given degree-two class. -/
theorem SplitPoles.principal_of_same (h : SplitPoles x p q) (hg : genusFF K F = 1)
    (hvw : v ≠ w) (hf : Place.SamePencilFiber x v w) :
    IsPrincipal (pair v w - pair p q) := by
  rcases hf with ⟨t, hv, hw⟩ | ⟨hv, hw⟩
  · obtain ⟨s, hs, _⟩ := existsUnique_partner hg p q v
    have ht := ord_pos_of_value h hw
    rw [h.fiber_orders hg hv hs] at ht
    have h₀ : 0 ≤ pair p q w := pair_nonneg p q w
    have he := (positive_pair (show 0 < pair v s w by omega)).resolve_left hvw.symm
    exact he.symm ▸ hs
  · have ha : 0 < pair p q v := by rw [h.2]; omega
    have hb : 0 < pair p q w := by rw [h.2]; omega
    have he : pair v w = pair p q := by
      rcases positive_pair ha with a | a <;> rcases positive_pair hb with b | b
      · exact (hvw (a.trans b.symm)).elim
      · rw [a, b]
      · rw [a, b, pair_comm]
      · exact (hvw (a.trans b.symm)).elim
    rw [he, sub_self]
    exact mem_principal.mp (zero_mem _)

end AlgebraicCurve.DoublePencil
