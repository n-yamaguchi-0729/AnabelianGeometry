/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.FieldExtensions.TensorProductPrime
public import Nyll.SchemeTheory.RingTheory.Smooth.DifferentialCriteria
public import Mathlib.RingTheory.Smooth.Locus

/-! # Descent of smoothness from a neighborhood of a section and its complement -/

public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Smoothness on the complement and on an étale chart that covers
the section implies smoothness of the original algebra. -/
theorem smooth_of_affine_etale_and_away
    {B R A N : Type u} [CommRing B] [CommRing R] [CommRing A] [CommRing N]
    [Algebra B R] [Algebra R A] [Algebra R N]
    [Algebra B A] [Algebra B N] [IsScalarTower B R A] [IsScalarTower B R N]
    [Algebra.Etale R A] [Algebra.Smooth B R] [Algebra.FinitePresentation B N]
    (a : R)
    (hAway : (Localization.awayMap (algebraMap R N) a).Etale)
    (hLocal : Algebra.Smooth B (A ⊗[R] N))
    (cover : ∀ p : PrimeSpectrum R, a ∈ p.asIdeal →
      ∃ q : PrimeSpectrum A, PrimeSpectrum.comap (algebraMap R A) q = p) :
    Algebra.Smooth B N := by
  let W := A ⊗[R] N
  let : Algebra N W := Algebra.TensorProduct.rightAlgebra
  let : IsScalarTower B N W := IsScalarTower.of_algebraMap_eq fun b ↦ by
    change algebraMap B A b ⊗ₜ[R] (1 : N) = (1 : A) ⊗ₜ[R] algebraMap B N b
    rw [IsScalarTower.algebraMap_apply B R A, IsScalarTower.algebraMap_apply B R N]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (algebraMap B R b)
  let : Algebra.Etale N W := Algebra.Etale.of_equiv (Algebra.TensorProduct.commRight R N A)
  let : Algebra.Smooth N W := (Algebra.Etale.iff_formallyUnramified_and_smooth.mp ‹_›).2
  let : Algebra.Smooth B W := hLocal
  let N₀ := Localization.Away (algebraMap R N a)
  have hAwayComp : ((Localization.awayMap (algebraMap R N) a).comp
      (algebraMap R (Localization.Away a))).Etale :=
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway a)) hAway
  have hAwayMap : (Localization.awayMap (algebraMap R N) a).comp
      (algebraMap R (Localization.Away a)) = algebraMap R N₀ := by
    apply RingHom.ext
    intro r
    change IsLocalization.Away.map _ _ (algebraMap R N) a
      (algebraMap R (Localization.Away a) r) = _
    rw [IsLocalization.Away.map, IsLocalization.map_eq, IsScalarTower.algebraMap_apply R N N₀]
  let : Algebra.Etale R N₀ := RingHom.etale_algebraMap.mp (hAwayMap ▸ hAwayComp)
  let : Algebra.Smooth R N₀ := (Algebra.Etale.iff_formallyUnramified_and_smooth.mp ‹_›).2
  have hSmoothAway : Algebra.Smooth B N₀ := Algebra.Smooth.comp B R N₀
  refine ⟨(Algebra.smoothLocus_eq_univ_iff (R := B) (A := N)).mp ?_, inferInstance⟩
  apply Set.eq_univ_of_forall
  intro p
  by_cases ha : algebraMap R N a ∈ p.asIdeal
  · have hmem : a ∈ (PrimeSpectrum.comap (algebraMap R N) p).asIdeal := ha
    obtain ⟨q, hq⟩ := cover (PrimeSpectrum.comap (algebraMap R N) p) hmem
    obtain ⟨P, _, hP⟩ := PrimeSpectrum.exists_tensorProduct_of_comap_eq R A N q p hq
    have hP' : P.asIdeal.under N = p.asIdeal := congrArg PrimeSpectrum.asIdeal hP
    exact Algebra.IsSmoothAt.of_isSmoothAt_of_smooth B N W P.asIdeal inferInstance p.asIdeal hP'
  · exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth (R := B) (A := N)).mpr hSmoothAway ha

end EtaleFundamentalGroups.Kummer
