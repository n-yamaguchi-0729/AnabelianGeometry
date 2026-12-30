/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.FiniteExtensions
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticExtension
public import Nyll.GaloisCohomology.HilbertianFields.Galois.FiniteExtension
import Mathlib.GroupTheory.IndexNormal

/-!
# Infinitely many quadratic extensions of a Hilbertian field

Specializing a quadratic family over a finite separable extension
gives a quadratic extension of the base escaping that extension.
This proves the non-smallness assertion of Fried–Jarden, Lemma 19.2.5.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial IntermediateField ProCGroups.FiniteGeneration

universe u v

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- Over a Hilbertian field one can choose a quadratic extension
linearly disjoint from any prescribed finite separable extension. -/
theorem IsHilbertian.exists_adjoin_quadratic (hK : IsHilbertian K)
    (E : IntermediateField K Ω) [FiniteDimensional K E] :
    ∃ x : Ω, Module.finrank K K⟮x⟯ = 2 ∧ Module.finrank E E⟮x⟯ = 2 := by
  let p := quadraticFamily (MvPolynomial.X (R := E) ())
  have hi := quadraticFamily_irreducible E Unit ()
  have hs : (p.map (algebraMap _ (FractionRing (MvPolynomial Unit E)))).Separable := by
    unfold p
    rw [quadraticFamily_map] at hi ⊢
    exact quadraticFamily_separable hi
  obtain ⟨a, ha⟩ := hK.finite_specialization p hi hs
  apply HilbertianFields.exists_adjoin_quadratic E (a := a ())
  unfold p at ha
  rwa [quadraticFamily_map, MvPolynomial.eval_X] at ha

/-- A Hilbertian field has infinitely many quadratic extensions in
its separable closure, in every characteristic. -/
theorem IsHilbertian.infinite_quadratic_extensions (hK : IsHilbertian K) (Ω : Type v)
    [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] :
    Set.Infinite {F : IntermediateField K Ω | Module.finrank K F = 2} :=
  infinite_quadratic_extensions_of_adjoin fun E _ ↦
    hK.exists_adjoin_quadratic E

/-- Every separable closure of a Hilbertian field has a Galois
group with infinitely many open normal subgroups of index two. -/
theorem IsHilbertian.infinite_index_two (hK : IsHilbertian K) (Ω : Type v)
    [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] :
    Set.Infinite {H : Subgroup Gal(Ω/K) | H.Normal ∧ IsOpen (H : Set Gal(Ω/K)) ∧
      H.index = 2} := by
  intro hf
  have hinj : Function.Injective (fixingSubgroup (F := K) (E := Ω)) :=
    Function.LeftInverse.injective (g := fixedField)
      (fun E ↦ InfiniteGalois.fixedField_fixingSubgroup E)
  apply hK.infinite_quadratic_extensions Ω
  apply Set.Finite.of_injOn _ hinj.injOn hf
  intro F hF
  have hd : Module.finrank K F = 2 := hF
  have : FiniteDimensional K F :=
    FiniteDimensional.of_finrank_pos ((show 0 < (2 : ℕ) by decide).trans_eq hd.symm)
  rw [finrank_eq_fixingSubgroup_index Ω] at hd
  exact ⟨Subgroup.normal_of_index_eq_two hd, F.fixingSubgroup_isOpen, hd⟩

/-- The absolute Galois group of a Hilbertian field is not small. -/
theorem IsHilbertian.not_small (hK : IsHilbertian K) (Ω : Type v)
    [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] :
    ¬ HasFiniteOpenSubgroupsOfIndex Gal(Ω/K) :=
  fun hs ↦ hK.infinite_quadratic_extensions Ω
    (finite_intermediateFields_of_small hs (show 0 < 2 by decide))

end HilbertianFields
