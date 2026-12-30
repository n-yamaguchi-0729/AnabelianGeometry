/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkBaseLocalization
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNormalDomain
public import StacksFrontier.RingTheory.DiscreteValuationRing.Unramified
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNoetherian

/-!
# DVR geometric stalks from the ordinary local ring

The stalk is ind-étale over the ordinary local ring of the selected prime.
Noetherian ascent, flatness and the maximal-ideal formula give the
DVR criterion for the stalk.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

universe u

private theorem dvr_of_local_ind_etale
    {P H : Type u} [CommRing P] [IsDomain P] [IsDiscreteValuationRing P]
    [CommRing H] [IsDomain H] [IsLocalRing H]
    [Algebra P H] [IsLocalHom (algebraMap P H)]
    (h : (CommAlgCat.etale.{u} P).ind.{u} (CommAlgCat.of P H)) :
    IsDiscreteValuationRing H := by
  have : IsNoetherianRing H := StacksDraft.isNoetherianRing_of_indEtale h
  have : Module.Flat P H := CommAlgCat.flat_of_ind_etale h
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible P
  have hm : (maximalIdeal P).map (algebraMap P H) = maximalIdeal H :=
    CommAlgCat.map_maximalIdeal_of_ind_etale h
  rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hm
  have hreg : IsSMulRegular H (algebraMap P H π) :=
    IsSMulRegular.of_flat (IsSMulRegular.of_right_eq_zero_of_smul fun x hx =>
      (mul_eq_zero.mp hx).resolve_left hπ.ne_zero)
  obtain ⟨_, hDVR, _⟩ := isDiscreteValuationRing_of_maximalIdeal_eq_span hm.symm hreg
  exact hDVR

section AtPrime

variable {R Ω : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field Ω] (φ : R →+* Ω)
  [IsDiscreteValuationRing (Localization.AtPrime (geometricBasePrime φ).asIdeal)]

omit [IsIntegrallyClosed R] in
/-- The ordinary local uniformizer generates the maximal ideal of the
actual geometric stalk. -/
theorem geometricStalk_maximalIdeal_eq_span_baseLocal_uniformizer
    (π : Localization.AtPrime (geometricBasePrime φ).asIdeal) (hπ : Irreducible π) :
    maximalIdeal (geometricStalk (Spec.map (CommRingCat.ofHom φ))) =
      Ideal.span {geometricStalkBaseLocalizationMap φ π} := by
  let P := Localization.AtPrime (geometricBasePrime φ).asIdeal
  let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra P H := (geometricStalkBaseLocalizationMap φ).toAlgebra
  have : IsLocalHom (algebraMap P H) := geometricStalkBaseLocalizationMap_isLocalHom φ
  have hm : (maximalIdeal P).map (algebraMap P H) = maximalIdeal H :=
    CommAlgCat.map_maximalIdeal_of_ind_etale (geometricStalkBaseLocalizationMap_ind_etale φ)
  rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hm
  exact hm.symm

/-- If the actual ordinary local ring at a point is a DVR, its actual
geometric stalk is a DVR. -/
theorem geometricStalk_isDiscreteValuationRing_of_baseLocalization :
    IsDiscreteValuationRing (geometricStalk (Spec.map (CommRingCat.ofHom φ))) := by
  let P := Localization.AtPrime (geometricBasePrime φ).asIdeal
  let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra P H := (geometricStalkBaseLocalizationMap φ).toAlgebra
  have : IsLocalHom (algebraMap P H) := geometricStalkBaseLocalizationMap_isLocalHom φ
  exact dvr_of_local_ind_etale (geometricStalkBaseLocalizationMap_ind_etale φ)

end AtPrime

variable {R Ω : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field Ω] (φ : R →+* Ω) [IsLocalHom φ]

/-- A closed-point stalk of a DVR is a DVR. -/
instance geometricStalk_isDiscreteValuationRing :
    IsDiscreteValuationRing (geometricStalk (Spec.map (CommRingCat.ofHom φ))) := by
  let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
  have : IsLocalHom (algebraMap R H) := geometricStalkStructureMap_isLocalHom φ
  exact dvr_of_local_ind_etale (geometricStalk_ind_etale φ)

end EtaleFundamentalGroups.StrictHenselian
