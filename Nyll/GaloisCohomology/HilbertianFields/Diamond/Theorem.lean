/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Branches.Automorphisms
public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Points
public import Nyll.GaloisCohomology.HilbertianFields.Galois.FiniteExtension
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Density
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Projection
public import Nyll.GaloisCohomology.HilbertianFields.Rings.Basic

/-!
# Haran's diamond theorem

If an intermediate field of the compositum of two Galois extensions of
a Hilbertian field lies in neither branch, it is Hilbertian. We prove a
simultaneous specialization statement using cubic evaluations and the
action of the Galois group on an ultrapower.

See Fried–Jarden, Theorem 15.2.3.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField Diamond Filter

universe u v

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- One choice of the element works at the level of Hilbert filters,
simultaneously for every finite family of coordinates. -/
theorem exists_tendsto_hilbertFilter_of_diamond [Infinite K]
    (M A B : IntermediateField K Ω) [IsGalois K A] [IsGalois K B]
    (hsub : M ≤ A ⊔ B) (hA : ¬ M ≤ A) (hB : ¬ M ≤ B) :
    ∃ m : M, ∀ (ι : Type) [Finite ι],
      Tendsto (fun a => cubicValue (algebraMap K M ∘ a) m)
        (hilbertFilter K (ι × Fin 4)) (hilbertFilter M ι) := by
  by_cases hfin : FiniteDimensional K M
  · refine ⟨0, ?_⟩
    intro ι _
    have he : (fun a : ι × Fin 4 → K => cubicValue (algebraMap K M ∘ a) (0 : M)) =
        fun a i => algebraMap K M (a (i, 0)) := by
      funext a i
      simp only [cubicValue, Fin.isValue, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
    rw [he]
    apply (tendsto_hilbertFilter_iff _).mpr
    intro D hx
    have hp : IsHilbertPoint K (germTuple D (fun a i => a (i, 0))) :=
      hx.comp (fun i => (i, 0)) (fun _ _ h => congrArg Prod.fst h)
    have ht := hp.finite_extension M
    rw [germMap_tuple] at ht
    exact ht
  have : Infinite Ω := Infinite.of_injective (algebraMap K Ω) (algebraMap K Ω).injective
  obtain ⟨H, J, u, v, m, hH, hJ, hfix, hu, hv, h₁, h₂, h₃⟩ :=
    exists_branch_automorphisms M A B hsub hA hB hfin
  refine ⟨m, ?_⟩
  intro ι _
  exact (tendsto_hilbertFilter_iff _).mpr fun _ hx =>
    hilbertPoint_of_branches hfix hu hv h₁ h₂ h₃ hx

/-- The coefficients of all cubics can be taken in any ring of
specialization for the ground field. -/
theorem IsHilbertianOver.diamond_specialization {R : Type*} [CommRing R] [Algebra R K]
    (hK : IsHilbertianOver R K)
    (M A B : IntermediateField K Ω) [IsGalois K A] [IsGalois K B]
    (hsub : M ≤ A ⊔ B) (hA : ¬ M ≤ A) (hB : ¬ M ≤ B) :
    ∃ m : M, ∀ (ι : Type) [Finite ι] (s : Finset (Polynomial (MvPolynomial ι M)))
      (q : MvPolynomial ι M), q ≠ 0 →
      (∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι M)))) ∧
        (f.map (algebraMap _ (FractionRing (MvPolynomial ι M)))).Separable) →
      ∃ a : ι × Fin 4 → R,
        cubicValue (algebraMap K M ∘ algebraMap R K ∘ a) m ∈ hilbertSet s q := by
  have : Infinite K := hK.isHilbertian.infinite
  obtain ⟨m, hm⟩ := exists_tendsto_hilbertFilter_of_diamond M A B hsub hA hB
  exact ⟨m, fun ι _ _ _ hq hs =>
    hK.exists_mem_of_tendsto (hm ι) (hilbertSet_mem_hilbertFilter hq hs)⟩

/-- The parameters in every separable Hilbert set can be chosen from the
span of the first four powers of one fixed element of the diamond field. -/
theorem IsHilbertian.diamond_specialization (hK : IsHilbertian K)
    (M A B : IntermediateField K Ω) [IsGalois K A] [IsGalois K B]
    (hsub : M ≤ A ⊔ B) (hA : ¬ M ≤ A) (hB : ¬ M ≤ B) :
    ∃ m : M, ∀ (ι : Type) [Finite ι] (s : Finset (Polynomial (MvPolynomial ι M)))
      (q : MvPolynomial ι M), q ≠ 0 →
      (∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι M)))) ∧
        (f.map (algebraMap _ (FractionRing (MvPolynomial ι M)))).Separable) →
      ∃ a : ι × Fin 4 → K, cubicValue (algebraMap K M ∘ a) m ∈ hilbertSet s q :=
  (isHilbertianOver_self_iff.mpr hK).diamond_specialization M A B hsub hA hB

/-- **Haran's diamond theorem** for two arbitrary Galois extensions of a
Hilbertian field in a common Galois overfield. -/
theorem IsHilbertian.diamond (hK : IsHilbertian K)
    (M A B : IntermediateField K Ω) [IsGalois K A] [IsGalois K B]
    (hsub : M ≤ A ⊔ B) (hA : ¬ M ≤ A) (hB : ¬ M ≤ B) : IsHilbertian M := by
  obtain ⟨m, h⟩ := hK.diamond_specialization M A B hsub hA hB
  intro ι _ s q hq hs
  obtain ⟨a, ha⟩ := h ι s q hq hs
  exact ⟨_, ha⟩

end HilbertianFields
