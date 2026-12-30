/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Hilbert sets and Hilbertian fields

A finite family of separable irreducible polynomials over the rational
function field must stay irreducible at some common specialization, avoiding a
prescribed hypersurface. We use polynomial coefficients after clearing
denominators and allow the family to be empty. See Fried–Jarden, §13.1.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

universe u

variable {K : Type u} [Field K] {ι : Type*}

/-- A Hilbert subset of affine space. The auxiliary polynomial cuts out the
exceptional locus to be avoided by the specialization. -/
def hilbertSet (s : Finset (Polynomial (MvPolynomial ι K))) (q : MvPolynomial ι K) :
    Set (ι → K) :=
  {a | MvPolynomial.eval a q ≠ 0 ∧ ∀ f ∈ s, Irreducible (f.map (MvPolynomial.eval a))}

/-- A field is Hilbertian if every separable Hilbert set is nonempty. -/
def IsHilbertian (K : Type u) [Field K] : Prop :=
  ∀ (ι : Type) [Finite ι] (s : Finset (Polynomial (MvPolynomial ι K))) (q : MvPolynomial ι K),
    q ≠ 0 → (∀ f ∈ s,
      Irreducible (f.map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))) ∧
      (f.map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))).Separable) →
    (hilbertSet s q).Nonempty

/-- Combining the polynomial families and multiplying the exceptions realizes
the intersection of two Hilbert sets. -/
theorem hilbertSet_union [DecidableEq (Polynomial (MvPolynomial ι K))]
    (s t : Finset (Polynomial (MvPolynomial ι K))) (q r : MvPolynomial ι K) :
    hilbertSet (s ∪ t) (q * r) = hilbertSet s q ∩ hilbertSet t r := by
  ext a
  simp only [hilbertSet, Set.mem_ofPred_eq, Set.mem_inter_iff, map_mul, mul_ne_zero_iff,
    Finset.mem_union]
  grind

/-- A separable Hilbert set over a Hilbertian field meets every nonempty
principal open defined by a nonzero polynomial over that field. -/
theorem IsHilbertian.exists_avoiding (hK : IsHilbertian K) {σ : Type} [Finite σ]
    {s : Finset (Polynomial (MvPolynomial σ K))} {q : MvPolynomial σ K} (hq : q ≠ 0)
    (hs : ∀ f ∈ s,
      Irreducible (f.map (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))) ∧
      (f.map (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))).Separable)
    {r : MvPolynomial σ K} (hr : r ≠ 0) :
    ∃ a ∈ hilbertSet s q, MvPolynomial.eval a r ≠ 0 := by
  obtain ⟨a, ha, he⟩ := hK σ s (q * r) (mul_ne_zero hq hr) hs
  rw [map_mul, mul_ne_zero_iff] at ha
  exact ⟨a, ⟨ha.1, he⟩, ha.2⟩

end HilbertianFields
