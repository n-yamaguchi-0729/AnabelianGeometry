/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.ResidueClasses

/-!
# A polynomial identity from interpolation

The product over the finitely many root residues vanishes on a detecting
grid. Since the polynomial ring is a domain, one of the substitutions
must vanish identically.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R : Type*} [CommRing R]

private theorem degree_prod_le {α L : Type*} [Field L] {E : ℕ} (s : Finset α)
    (f : α → MvPolynomial ι L) (h : ∀ r, (f r).totalDegree ≤ E) :
    (∏ r ∈ s, f r).totalDegree ≤ s.card * E := by
  refine (MvPolynomial.totalDegree_finsetProd _ f).trans ?_
  calc
    ∑ r ∈ s, (f r).totalDegree ≤ ∑ _r ∈ s, E := Finset.sum_le_sum fun i _ ↦ h i
    _ = s.card * E := by rw [Finset.sum_const, smul_eq_mul]

/-- A monic integral family with a good reduction and an integral root
at every integral parameter admits a polynomial root over the fraction
field after a nondegenerate affine change of parameters. -/
theorem exists_zero_substitution [Finite ι] [IsDomain R] [Infinite R]
    (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L] (v : AbsoluteValue R ℕ)
    {F : Polynomial (MvPolynomial ι R)} (hF : F.Monic)
    (hroot : ∀ w : ι → R, ∃ y : R, (fibre F w).eval y = 0)
    {c : ι → R} {p : R} (hp : Prime p) (hp' : 1 < v p) (hs : SimpleResidues F c p) :
    ∃ (t : R) (g : MvPolynomial ι L), t ≠ 0 ∧ substitute c t (algebraMap R L) g F = 0 := by
  obtain ⟨r, E, hE⟩ := exists_residue_interpolation L v hF hroot hp hp' hs
  obtain ⟨D, hD⟩ := exists_substitution_degree (algebraMap R L) F E
  obtain ⟨s, hs'⟩ := exists_detecting_grid (ι := ι) (algebraMap R L)
    (IsFractionRing.injective R L) (r.card * D)
  obtain ⟨t, g, ht, hg, h⟩ := hE s (fun i ↦ i.val)
  let f := fun a ↦ substitute c t (algebraMap R L) (g a) F
  have h₁ : ∏ a ∈ r, f a = 0 := by
    apply hs' _ (degree_prod_le r f fun a ↦ hD c t (g a) (hg a))
    intro n hn
    obtain ⟨a, ha, ha'⟩ := h ⟨n, hn⟩
    rw [map_prod]
    exact Finset.prod_eq_zero ha ha'
  obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp h₁
  exact ⟨t, g a, ht, ha⟩

end HilbertianFields.IntegralSpecialization
