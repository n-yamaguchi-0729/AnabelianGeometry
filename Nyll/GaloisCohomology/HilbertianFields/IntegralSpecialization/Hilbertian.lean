/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Specialization
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Criteria

/-!
# Integral points of Hilbert sets

The single-equation argument supplies integral specializations for a
finite family of separable irreducible polynomials. We construct the
Hilbert point on integral tuples to retain this stronger conclusion.
-/

@[expose] public section

namespace HilbertianFields

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  (w : AbsoluteValue R ℕ) (hw : ∃ a, 1 < w a)

include hw

/-- Every separable Hilbert set over the fraction field of a
unique factorization domain with a nontrivial natural-valued absolute
value contains a point from the domain. -/
theorem exists_integral_mem_hilbertSet {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]
    {ι : Type} [Finite ι] (s : Finset (Polynomial (MvPolynomial ι L))) (q : MvPolynomial ι L)
    (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι L)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι L)))).Separable) :
    ∃ a : ι → R, algebraMap R L ∘ a ∈ hilbertSet s q := by
  obtain ⟨D, hx⟩ := exists_hilbertPoint_of_no_root (fun n : ι → R ↦ algebraMap R L ∘ n)
    (exists_integral_eval_no_root w hw)
  exact (hx.eventually_mem_hilbertSet s q hq hs).exists

/-- A natural-valued absolute value taking some value greater than one
makes the fraction field of a unique factorization domain
Hilbertian. -/
theorem isHilbertian_of_absoluteValue (L : Type*) [Field L] [Algebra R L]
    [IsFractionRing R L] : IsHilbertian L := by
  intro ι _ s q hq hs
  obtain ⟨a, ha⟩ := exists_integral_mem_hilbertSet w hw s q hq hs
  exact ⟨_, ha⟩

end HilbertianFields
