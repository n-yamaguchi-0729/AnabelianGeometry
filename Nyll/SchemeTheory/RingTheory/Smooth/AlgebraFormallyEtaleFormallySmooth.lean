/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Formal étaleness and relative dimension for standard smooth algebras
-/

public section

open KaehlerDifferential
open scoped TensorProduct

/-- A standard smooth algebra has the relative dimension of a submersive presentation. -/
theorem Algebra.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsStandardSmooth R S] :
    ∃ n, Algebra.IsStandardSmoothOfRelativeDimension n R S := by
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := S)
  exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

theorem Algebra.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension_of_field
    {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]
    [Algebra.IsStandardSmooth k B] :
    ∃ n, Algebra.IsStandardSmoothOfRelativeDimension n k B :=
  Algebra.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension k B

/-- If `T` is formally smooth over `R` and the base change map on differentials is bijective,
then `T` is formally étale over `S`. -/
theorem Algebra.FormallyEtale.of_formallySmooth_of_bijective_mapBaseChange
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R S T)) :
    Algebra.FormallyEtale S T := by
  refine (Algebra.formallyEtale_iff S T).mpr ⟨?_, ?_⟩
  · have hmap : KaehlerDifferential.map R S T T = 0 :=
      (LinearMap.surjective_iff_eq_zero_of_exact
        (KaehlerDifferential.exact_mapBaseChange_map R S T)).mp h.2
    have hrange := LinearMap.range_eq_top.mpr (KaehlerDifferential.map_surjective R S T)
    rw [hmap, LinearMap.range_zero] at hrange
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have hx : x ∈ (⊥ : Submodule T Ω[T⁄S]) := hrange.symm ▸ Submodule.mem_top
    rwa [Submodule.mem_bot] at hx
  · have : Subsingleton (Algebra.H1Cotangent R T) :=
      Algebra.FormallySmooth.subsingleton_h1Cotangent
    have hz : Algebra.H1Cotangent.map R S T T = 0 := by
      apply LinearMap.ext
      intro x
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    have hinj : Function.Injective (Algebra.H1Cotangent.δ R S T) :=
      (LinearMap.injective_iff_eq_zero_of_exact (Algebra.H1Cotangent.exact_map_δ R S T)).mpr hz
    have hzero : Algebra.H1Cotangent.δ R S T = 0 :=
      (LinearMap.injective_iff_eq_zero_of_exact
        (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T)).mp h.1
    exact ⟨fun x y => hinj (by rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply])⟩

/-- A formally unramified map between standard smooth algebras of equal relative dimension
is étale. -/
theorem Algebra.Etale.of_formallyUnramified_of_isStandardSmoothOfRelativeDimension
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R S]
    [Algebra.IsStandardSmoothOfRelativeDimension n R T]
    [Algebra.FormallyUnramified S T] :
    Algebra.Etale S T := by
  have : Algebra.IsStandardSmooth R S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : Algebra.IsStandardSmooth R T :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange R S T) :=
    (LinearMap.surjective_iff_eq_zero_of_exact
      (KaehlerDifferential.exact_mapBaseChange_map R S T)).mpr
      (LinearMap.ext fun _ => Subsingleton.elim _ _)
  have hbij : Function.Bijective (KaehlerDifferential.mapBaseChange R S T) := by
    cases subsingleton_or_nontrivial T with
    | inl hT =>
        exact ⟨fun a b _ => Subsingleton.elim a b, hsurj⟩
    | inr hT =>
        have : Nontrivial S := (algebraMap S T).domain_nontrivial
        have hS : Module.finrank S Ω[S⁄R] = n :=
          Module.finrank_eq_of_rank_eq
            (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)
        have hfinrankT : Module.finrank T Ω[T⁄R] = n :=
          Module.finrank_eq_of_rank_eq
            (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)
        let e : T ⊗[S] Ω[S⁄R] ≃ₗ[T] Ω[T⁄R] :=
          LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_baseChange, hS, hfinrankT])
        let g := e.symm.toLinearMap.comp (KaehlerDifferential.mapBaseChange R S T)
        have hg : Function.Surjective g := e.symm.surjective.comp hsurj
        have hinj := OrzechProperty.injective_of_surjective_endomorphism g hg
        exact ⟨fun x y hxy => hinj (congrArg e.symm hxy), hsurj⟩
  have : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_formallySmooth_of_bijective_mapBaseChange hbij
  have : Algebra.FinitePresentation S T :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R S T
  exact Algebra.Etale.mk
