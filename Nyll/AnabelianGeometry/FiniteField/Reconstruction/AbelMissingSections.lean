/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDegreeOne
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndependentPoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelOpenSums

/-! # Distinguishing a missing point by simultaneous section conditions -/

public section

universe u

namespace AlgebraicCurve.Divisor

variable {K F L : Type u} {α : Type*} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F]

/-- If subtracting each excluded point kills all sections, the whole
effective system avoids the excluded points. -/
theorem avoids_of_ell_sub_point_zero (y : α → Place K F) (B : Divisor K F)
    (hz : ∀ v, v ∉ Set.range y → ell (B - Finsupp.single v 1) = 0)
    (E : Divisor K F) (he : E ∈ completeLinearSystem B) (v : Place K F)
    (hv : v ∉ Set.range y) : E v = 0 := by
  by_contra hn
  have hle : Finsupp.single v 1 ≤ E := by
    intro w
    have h : 0 ≤ E w := he.1 w
    by_cases hw : w = v
    · subst w
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hw]
      exact h
  refine (Nat.ne_of_gt ?_) (hz v hv)
  refine (ell_pos_iff_completeLinearSystem_nonempty v _).mpr
    ⟨E - Finsupp.single v 1, sub_nonneg.mpr hle, ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact he.2

variable [Algebra.EssFiniteType K F]
  [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L] [Infinite α]

/-- Given a point on the first curve and a degree-one class on the second
different from every excluded point, some tuple of length genus minus one
separates them. On the first curve the point is forced in every effective
representative. On the second an effective representative exists on the open.
This works also in genus one, with the empty tuple. -/
theorem exists_distinguishing_open_tuple
    (x : α → Place K F) (y : α → Place K L)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hfin : Set.Finite (Set.range y)ᶜ)
    (hg : 0 < genusFF K F) (hg' : genusFF K F = genusFF K L)
    (P : Place K F) (Q : Divisor K L) (hd : Q.degree = 1)
    (hQ : ∀ v, v ∉ Set.range y → ¬ IsPrincipal (Q - Finsupp.single v 1)) :
    ∃ t : Fin (genusFF K F - 1) → α,
      (∀ D ∈ completeLinearSystem
        (Finsupp.single P 1 + ∑ j, Finsupp.single (x (t j)) 1), D P ≠ 0) ∧
      ∃ E ∈ completeLinearSystem (Q + ∑ j, Finsupp.single (y (t j)) 1),
        ∀ v, v ∉ Set.range y → E v = 0 := by
  have : Finite {v : Place K L // v ∉ Set.range y} := hfin.to_subtype
  obtain ⟨C, hc⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  obtain ⟨C', hc'⟩ := exists_canonicalDivisor_genusFF_riemannRoch K L
  have hA : ell (C - Finsupp.single P 1) ≤ genusFF K F - 1 := by
    have h := hc (Finsupp.single P 1)
    rw [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one] at h
    have := ell_single_le_one_of_genus_pos P hg
    omega
  let V (v : {v : Place K L // v ∉ Set.range y}) := C' - (Q - Finsupp.single v.val 1)
  have hB (v : {v : Place K L // v ∉ Set.range y}) : ell (V v) ≤ genusFF K F - 1 := by
    have hdeg : degree (Q - Finsupp.single v.val 1) = 0 := by
      rw [map_sub, hd, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
        Nat.cast_one, mul_one, sub_self]
    have h := hc' (Q - Finsupp.single v.val 1)
    rw [hdeg] at h
    have hn : ¬ 0 < ell (Q - Finsupp.single v.val 1) := fun hpos =>
      hQ v.val v.property (mem_principal.mp (principal_of_section hdeg hpos))
    unfold V
    omega
  obtain ⟨t, ht, ht'⟩ := exists_simultaneous_ell_sub_points_zero x y hx hy
    (C - Finsupp.single P 1) V (genusFF K F - 1) hA hB
  let A : Divisor K F := ∑ j, Finsupp.single (x (t j)) 1
  let B : Divisor K L := ∑ j, Finsupp.single (y (t j)) 1
  have ha : degree A = ↑(genusFF K F - 1) := degree_sum_geometric_points fun i => x (t i)
  have hb : degree B = ↑(genusFF K F - 1) := degree_sum_geometric_points fun i => y (t i)
  refine ⟨t, ?_, ?_⟩
  · intro D hD hp
    have hlt := ell_sub_point_lt_of_avoids P hD hp
    change ell (Finsupp.single P 1 + A - Finsupp.single P 1) < ell (Finsupp.single P 1 + A)
      at hlt
    rw [add_sub_cancel_left] at hlt
    have heff : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one
    have hpos : 0 < ell A := by
      refine (ell_pos_iff_completeLinearSystem_nonempty P _).mpr ⟨A, heff, ?_⟩
      rw [sub_self]
      exact mem_principal.mp (AddSubgroup.zero_mem _)
    have h := hc (Finsupp.single P 1 + A)
    change ell (C - Finsupp.single P 1 - A) = 0 at ht
    rw [← sub_sub, ht, map_add, ha, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one] at h
    omega
  · obtain ⟨v⟩ : Nonempty α := inferInstance
    have hpos : 0 < ell (Q + B) := by
      have h := hc' (Q + B)
      rw [map_add, hd, hb] at h
      omega
    obtain ⟨E, he⟩ := (ell_pos_iff_completeLinearSystem_nonempty (y v) _).mp hpos
    refine ⟨E, he, avoids_of_ell_sub_point_zero y (Q + B) ?_ E he⟩
    intro w hw
    have hz : ell (C' - (Q - Finsupp.single w 1) - B) = 0 := ht' ⟨w, hw⟩
    have h := hc' (Q + B - Finsupp.single w 1)
    rw [show C' - (Q + B - Finsupp.single w 1) = C' - (Q - Finsupp.single w 1) - B by abel,
      hz, map_sub, map_add, hd, hb, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one] at h
    omega

end AlgebraicCurve.Divisor
