/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Criteria

/-!
# Density of separable Hilbert sets

The exceptional polynomial permits the removal of arbitrary hypersurfaces,
and hence of finitely many points in any one coordinate.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {K : Type*} [Field K] {ι : Type} [Finite ι]

/-- A polynomial vanishing on a separable Hilbert set over a Hilbertian
field is identically zero. -/
theorem IsHilbertian.eq_zero_of_eval_eq_zero (hK : IsHilbertian K)
    {s : Finset (Polynomial (MvPolynomial ι K))} {q : MvPolynomial ι K} (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι K)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable)
    {r : MvPolynomial ι K} (hr : ∀ a ∈ hilbertSet s q, MvPolynomial.eval a r = 0) : r = 0 := by
  by_contra hn
  obtain ⟨a, ha, he⟩ := hK.exists_avoiding hq hs hn
  exact he (hr a ha)

/-- Prescribe a finite set of excluded values in any chosen coordinate. -/
theorem IsHilbertian.exists_notMem (hK : IsHilbertian K)
    {s : Finset (Polynomial (MvPolynomial ι K))} {q : MvPolynomial ι K} (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι K)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable)
    (i : ι) (t : Finset K) : ∃ a ∈ hilbertSet s q, a i ∉ t := by
  have hn : (∏ b ∈ t, (MvPolynomial.X i - MvPolynomial.C b)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun b _ hb => ?_
    have h := congrArg (MvPolynomial.eval (fun _ : ι => b + 1)) hb
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, add_sub_cancel_left,
      map_zero, one_ne_zero] at h
  obtain ⟨a, ha, he⟩ := hK.exists_avoiding hq hs hn
  rw [map_prod, Finset.prod_ne_zero_iff] at he
  exact ⟨a, ha, fun hi => he _ hi (by
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self])⟩

/-- Every coordinate projection of a separable Hilbert set is infinite. -/
theorem IsHilbertian.infinite_image (hK : IsHilbertian K)
    {s : Finset (Polynomial (MvPolynomial ι K))} {q : MvPolynomial ι K} (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι K)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable)
    (i : ι) : ((fun a => a i) '' hilbertSet s q).Infinite := by
  intro h
  obtain ⟨a, ha, hn⟩ := hK.exists_notMem hq hs i h.toFinset
  exact hn (h.mem_toFinset.mpr ⟨a, ha, rfl⟩)

/-- A Hilbertian field is infinite. -/
theorem IsHilbertian.infinite (hK : IsHilbertian K) : Infinite K := by
  have h := hK.infinite_image (s := ∅) (q := (1 : MvPolynomial Unit K))
    one_ne_zero (fun b hb => (Finset.notMem_empty b hb).elim) ()
  exact h.to_subtype.of_injective Subtype.val Subtype.val_injective

end HilbertianFields
