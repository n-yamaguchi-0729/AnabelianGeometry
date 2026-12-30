/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Criteria

/-!
# Specialization in a subring and Hilbertian domains

We keep the field and the parameter ring separate. This allows, for
example, a number field as the coefficient field and ordinary integers
as the parameters.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial Filter

universe u v

variable {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]

/-- Every separable Hilbert set over `K` meets the image of `R` in each
coordinate. We use this also when `K` is larger than the fraction field. -/
def IsHilbertianOver (R K : Type*) [CommRing R] [Field K] [Algebra R K] : Prop :=
  ∀ (ι : Type) [Finite ι] (s : Finset (Polynomial (MvPolynomial ι K))) (q : MvPolynomial ι K),
    q ≠ 0 → (∀ f ∈ s,
      Irreducible (f.map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))) ∧
      (f.map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))).Separable) →
    ∃ a : ι → R, algebraMap R K ∘ a ∈ hilbertSet s q

/-- A Hilbertian domain in the sense of Fried–Jarden, §14.4. -/
def IsHilbertianRing (R : Type*) [CommRing R] [IsDomain R] : Prop :=
  IsHilbertianOver R (FractionRing R)

/-- Finding all specializations in the subring implies Hilbertianity. -/
theorem IsHilbertianOver.isHilbertian (h : IsHilbertianOver R K) : IsHilbertian K := by
  intro ι _ s q hq hs
  obtain ⟨a, ha⟩ := h ι s q hq hs
  exact ⟨_, ha⟩

/-- For a field as its own coefficient ring the relative condition is
the usual notion of a Hilbertian field. -/
theorem isHilbertianOver_self_iff : IsHilbertianOver K K ↔ IsHilbertian K :=
  ⟨IsHilbertianOver.isHilbertian, fun h ι _ s q hq hs => h ι s q hq hs⟩

/-- Parameters allowed in a larger coefficient ring can realize every
specialization that was possible using a smaller one. -/
theorem IsHilbertianOver.overring (h : IsHilbertianOver R K)
    (S : Type*) [CommRing S] [Algebra R S] [Algebra S K] [IsScalarTower R S K] :
    IsHilbertianOver S K := by
  intro ι _ s q hq hs
  obtain ⟨a, ha⟩ := h ι s q hq hs
  refine ⟨algebraMap R S ∘ a, ?_⟩
  rw [IsScalarTower.algebraMap_eq R S K] at ha
  exact ha

/-- A change of parameters preserving Hilbert filters can be specialized
using any ring of specializations for the source. -/
theorem IsHilbertianOver.exists_mem_of_tendsto {E : Type*} [Field E]
    (hK : IsHilbertianOver R K) {ι : Type} [Finite ι] {κ : Type*}
    {f : (ι → K) → κ → E} (hf : Tendsto f (hilbertFilter K ι) (hilbertFilter E κ))
    {C : Set (κ → E)} (hC : C ∈ hilbertFilter E κ) :
    ∃ a : ι → R, f (algebraMap R K ∘ a) ∈ C := by
  obtain ⟨t, r, hr, ht, hp⟩ := mem_hilbertFilter_iff.mp (tendsto_def.mp hf _ hC)
  obtain ⟨a, ha⟩ := hK ι t r hr ht
  exact ⟨a, hp ha⟩

/-- Transfer a choice of parameter ring through an extension of the
coefficient field when the inclusion preserves the Hilbert filter. -/
theorem IsHilbertianOver.of_tendsto (h : IsHilbertianOver R K)
    {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (ht : ∀ (ι : Type) [Finite ι],
      Tendsto (fun a => algebraMap K L ∘ a) (hilbertFilter K ι) (hilbertFilter L ι)) :
    IsHilbertianOver R L := by
  intro ι _ s q hq hs
  obtain ⟨a, ha⟩ := h.exists_mem_of_tendsto (ht ι) (hilbertSet_mem_hilbertFilter hq hs)
  refine ⟨a, ?_⟩
  rw [IsScalarTower.algebraMap_eq R K L]
  exact ha

/-- The separable no-root criterion with every parameter constrained to
the image of the ring. -/
theorem isHilbertianOver_of_no_root
    (h : ∀ (ι : Type) [Finite ι] (p : Polynomial (MvPolynomial ι K)) (q : MvPolynomial ι K),
      q ≠ 0 → (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable →
        (∀ r : FractionRing (MvPolynomial ι K), aeval r p ≠ 0) →
        ∃ a : ι → R, MvPolynomial.eval (algebraMap R K ∘ a) q ≠ 0 ∧
          ∀ b : K, eval₂ (MvPolynomial.eval (algebraMap R K ∘ a)) b p ≠ 0) :
    IsHilbertianOver R K := by
  intro ι _ s q hq hs
  obtain ⟨D, hx⟩ := exists_hilbertPoint_of_no_root
    (fun a : ι → R => algebraMap R K ∘ a) (h ι)
  exact (hx.eventually_mem_hilbertSet s q hq hs).exists

end HilbertianFields
