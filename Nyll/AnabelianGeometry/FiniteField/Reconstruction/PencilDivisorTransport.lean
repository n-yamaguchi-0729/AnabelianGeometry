/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelUniqueSystem

/-!
# Transporting a complete pencil one fiber at a time

A section vanishing at a specified place of a base-point-free complete
pencil is unique up to scalars. This compares the orders of two functions
after subtracting their respective values at that place.
-/

public section

namespace AlgebraicCurve.Divisor

variable {K F G : Type*} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]
  {D : Divisor K F}

private theorem single_le_of_sub_value {v : Place K F} {x : F} {t : K}
    (h : v.HasValue x t) (hn : x ≠ algebraMap K F t)
    (hD : 0 ≤ D) (hx : x ∈ LSpace D) {A : Divisor K F}
    (hA : ∀ w, A w = w.ord (x - algebraMap K F t)) :
    Finsupp.single v 1 ≤ D + A := by
  have hm : algebraMap K F t ∈ LSpace D :=
    (lSpace_mono hD) (algebraMap_mem_lSpace_zero t)
  have hb := (mem_lSpace_iff_ord.mp ((LSpace D).sub_mem hx hm)).resolve_left
    (sub_ne_zero.mpr hn)
  intro w
  rw [add_apply, hA]
  by_cases he : w = v
  · subst w
    rw [Finsupp.single_eq_same]
    have hp := ((v.hasValue_iff_mem_and_eq_or_ord_sub_pos x t).mp h).2.resolve_left hn
    have hd : 0 ≤ D v := hD v
    omega
  · rw [Finsupp.single_eq_of_ne he]
    have := hb w
    omega

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K G]

/-- Subtracting the values at corresponding places gives corresponding
principal divisors throughout a complete pencil without base points. -/
theorem ord_sub_value_of_complete_pencil (e : Place K F ≃ Place K G)
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    (hD : 0 ≤ D) (hℓ : ∀ w, ell (Finsupp.domCongr e D - Finsupp.single w 1) = 1)
    {v : Place K F} {x : F} {y : G} {a b : K}
    (hx : x ∈ LSpace D) (hy : y ∈ LSpace (Finsupp.domCongr e D))
    (hna : x ≠ algebraMap K F a) (hnb : y ≠ algebraMap K G b)
    (ha : v.HasValue x a) (hb : (e v).HasValue y b) (w : Place K F) :
    (e w).ord (y - algebraMap K G b) = w.ord (x - algebraMap K F a) := by
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  have : HasPrincipalDivisors K G := IsCurveOver.hasPrincipalDivisors
  obtain ⟨A, hA, _⟩ :=
    HasPrincipalDivisors.exists_divisor (K := K) _ (sub_ne_zero.mpr hna)
  obtain ⟨B, hB, _⟩ :=
    HasPrincipalDivisors.exists_divisor (K := K) _ (sub_ne_zero.mpr hnb)
  let T : Divisor K F ≃+ Divisor K G := Finsupp.domCongr e
  have hD' : 0 ≤ T D := fun z => hD (e.symm z)
  have hx' := (domCongr_le_iff e _ _).mpr (single_le_of_sub_value ha hna hD hx hA)
  have hs : Finsupp.domCongr e (Finsupp.single v (1 : ℤ)) = Finsupp.single (e v) 1 :=
    by rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  rw [hs, map_add] at hx'
  have hy' := single_le_of_sub_value hb hnb hD' hy hB
  have hp : 0 ≤ Finsupp.single (e v) (1 : ℤ) := Finsupp.single_nonneg.mpr zero_le_one
  have hA' : T D + T A ∈ completeLinearSystem (T D) := by
    refine ⟨hp.trans hx', ?_⟩
    rw [add_sub_cancel_left]
    exact (hpr A).mpr ⟨_, sub_ne_zero.mpr hna, hA⟩
  have hB' : T D + B ∈ completeLinearSystem (T D) := by
    refine ⟨hp.trans hy', ?_⟩
    rw [add_sub_cancel_left]
    exact ⟨_, sub_ne_zero.mpr hnb, hB⟩
  have hu := (ell_sub_eq_one_iff_unique_containing (e v) (T D) _ hp).mp (hℓ (e v))
  have he : B = T A := add_left_cancel (hu.unique ⟨hB', hy'⟩ ⟨hA', hx'⟩)
  rw [← hB, he, ← hA]
  change A (e.symm (e w)) = A w
  rw [e.symm_apply_apply]

end AlgebraicCurve.Divisor
