/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMissingSections

/-!
# Translating by points from an arbitrary infinite subset of a curve

Riemann–Roch lets one avoid a prescribed finite set in every effective
representative after adding a suitable tuple of length the genus.
This uses only infinitude of the set from which the tuple is chosen.
-/

public section

universe u

namespace AlgebraicCurve.Divisor

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- After adding a tuple from the given infinite subset, every effective
representative of the translated class misses all the forbidden points. -/
theorem exists_translate_avoiding_finite_set
    (U S : Set (Place K F)) (hu : U.Infinite) (hs : S.Finite)
    (D : Divisor K F) (hd : D.degree = 0) :
    ∃ t : Fin (genusFF K F) → U,
      let A := D + ∑ j, Finsupp.single (t j).val 1
      (completeLinearSystem A).Nonempty ∧
        ∀ E ∈ completeLinearSystem A, ∀ p ∈ S, E p = 0 := by
  have : Infinite U := hu.to_subtype
  have : Finite S := hs.to_subtype
  obtain ⟨p, -⟩ := hu.nonempty
  obtain ⟨C, hc⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  let V (v : S) := C - (D - Finsupp.single v.val 1)
  have hV (v : S) : ell (V v) ≤ genusFF K F := by
    have hn : degree (D - Finsupp.single v.val 1) = -1 := by
      rw [map_sub, hd, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
        Nat.cast_one, mul_one, zero_sub]
    have h := hc (D - Finsupp.single v.val 1)
    rw [hn, ell_eq_zero_of_degree_neg (hn.trans_lt neg_one_lt_zero)] at h
    unfold V
    omega
  have hneg : degree (-Finsupp.single p 1) < 0 := by
    rw [map_neg, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
    exact neg_one_lt_zero
  obtain ⟨t, -, ht⟩ := exists_simultaneous_ell_sub_points_zero
    (fun x : U => x.val) (fun x : U => x.val) Subtype.val_injective Subtype.val_injective
    (-Finsupp.single p 1) V (genusFF K F)
    (by rw [ell_eq_zero_of_degree_neg hneg]; exact Nat.zero_le _) hV
  let B : Divisor K F := ∑ j, Finsupp.single (t j).val 1
  have hb : degree B = ↑(genusFF K F) := degree_sum_geometric_points fun i => (t i).val
  refine ⟨t, ?_, ?_⟩
  · apply (ell_pos_iff_completeLinearSystem_nonempty p _).mp
    have h := hc (D + B)
    rw [map_add, hd, hb] at h
    change 0 < ell (D + B)
    omega
  · intro E he v hv
    refine avoids_of_ell_sub_point_zero (fun a : ↥(Sᶜ) => a.val) (D + B) ?_ E he v ?_
    swap
    · rintro ⟨a, rfl⟩
      exact a.property hv
    · intro w hw
      have hw' : w ∈ S := by
        by_contra h
        exact hw ⟨⟨w, h⟩, rfl⟩
      have hz : ell (C - (D - Finsupp.single w 1) - B) = 0 := ht ⟨w, hw'⟩
      have h := hc (D + B - Finsupp.single w 1)
      rw [show C - (D + B - Finsupp.single w 1) = C - (D - Finsupp.single w 1) - B by abel,
        hz, map_sub, map_add, hd, hb, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
        Nat.cast_one, mul_one] at h
      omega

end AlgebraicCurve.Divisor
