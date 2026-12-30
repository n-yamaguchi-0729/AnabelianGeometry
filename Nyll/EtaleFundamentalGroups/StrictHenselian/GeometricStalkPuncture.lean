/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFlat
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkStructure
public import Nyll.SchemeTheory.LocalGeometry.PuncturedSpectrum
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.RingHom.Etale
import StacksFrontier.RingTheory.Henselian.Henselization.Defs

/-!
# The closed fiber and puncture of the actual geometric stalk

The maximal ideal of an arbitrary local base ring generates the maximal ideal
of its geometric étale stalk by ind-étaleness.

Consequently the inverse image of the base closed point is exactly the stalk
closed point, and the actual punctured stalk spectrum is the base change of
the punctured base spectrum. No finiteness, reducedness, normality, dimension,
or separability assumption on the chosen geometric overfield is needed.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {R Ω : Type u} [CommRing R] [IsLocalRing R] [Field Ω]
  (φ : R →+* Ω) [IsLocalHom φ]

/-- The maximal ideal of the local base generates the maximal ideal of the
actual geometric étale stalk. -/
theorem geometricStalkStructureMap_map_maximalIdeal :
    (IsLocalRing.maximalIdeal R).map (geometricStalkStructureMap φ) =
      IsLocalRing.maximalIdeal (geometricStalk (Spec.map (CommRingCat.ofHom φ))) := by
  let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
  have : IsLocalHom (algebraMap R H) := geometricStalkStructureMap_isLocalHom φ
  exact CommAlgCat.map_maximalIdeal_of_ind_etale (geometricStalk_ind_etale φ)

/-- The closed fiber of the actual geometric stalk spectrum has exactly its
closed point as its underlying set. -/
theorem geometricStalkStructureMap_comap_eq_closedPoint_iff
    (x : PrimeSpectrum (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) :
    PrimeSpectrum.comap (geometricStalkStructureMap φ) x = IsLocalRing.closedPoint R ↔
      x = IsLocalRing.closedPoint (geometricStalk (Spec.map (CommRingCat.ofHom φ))) := by
  constructor
  · intro hx
    apply PrimeSpectrum.ext
    apply le_antisymm (IsLocalRing.le_maximalIdeal x.isPrime.ne_top')
    rw [← geometricStalkStructureMap_map_maximalIdeal φ]
    apply Ideal.map_le_iff_le_comap.mpr
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal hx).symm
  · rintro rfl
    exact IsLocalRing.comap_closedPoint (geometricStalkStructureMap φ)

/-- The inverse image of the punctured local spectrum is the actual punctured
geometric stalk spectrum, for an arbitrary local base ring. -/
theorem geometricStalkStructureMap_preimage_puncturedSpectrumOpen :
    Spec.map (CommRingCat.ofHom (geometricStalkStructureMap φ)) ⁻¹ᵁ
        Scheme.puncturedSpectrumOpen R =
      Scheme.puncturedSpectrumOpen (geometricStalk (Spec.map (CommRingCat.ofHom φ))) := by
  ext x
  change PrimeSpectrum.comap (geometricStalkStructureMap φ) x ≠ IsLocalRing.closedPoint R ↔
    x ≠ IsLocalRing.closedPoint (geometricStalk (Spec.map (CommRingCat.ofHom φ)))
  exact not_congr (geometricStalkStructureMap_comap_eq_closedPoint_iff φ x)

/-- The actual punctured geometric stalk spectrum is the pullback of the
punctured base spectrum along the actual stalk structure map. -/
def geometricStalkPuncturedSpectrumPullbackIso :
    pullback (Spec.map (CommRingCat.ofHom (geometricStalkStructureMap φ)))
        (Scheme.puncturedSpectrumInclusion R) ≅
      Scheme.puncturedSpectrum (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
  pullbackRestrictIsoRestrict
      (Spec.map (CommRingCat.ofHom (geometricStalkStructureMap φ)))
      (Scheme.puncturedSpectrumOpen R) ≪≫
    (Spec (CommRingCat.of (geometricStalk (Spec.map (CommRingCat.ofHom φ))))).isoOfEq
      (geometricStalkStructureMap_preimage_puncturedSpectrumOpen φ)

/-- The puncture comparison respects the canonical map to the full stalk
spectrum. -/
@[reassoc]
theorem geometricStalkPuncturedSpectrumPullbackIso_hom_inclusion :
    (geometricStalkPuncturedSpectrumPullbackIso φ).hom ≫
        Scheme.puncturedSpectrumInclusion
          (geometricStalk (Spec.map (CommRingCat.ofHom φ))) =
      pullback.fst (Spec.map (CommRingCat.ofHom (geometricStalkStructureMap φ)))
        (Scheme.puncturedSpectrumInclusion R) := by
  change ((pullbackRestrictIsoRestrict
      (Spec.map (CommRingCat.ofHom (geometricStalkStructureMap φ)))
      (Scheme.puncturedSpectrumOpen R)).hom ≫
    ((Spec (CommRingCat.of (geometricStalk (Spec.map (CommRingCat.ofHom φ))))).isoOfEq
      (geometricStalkStructureMap_preimage_puncturedSpectrumOpen φ)).hom) ≫
      (Scheme.puncturedSpectrumOpen
        (geometricStalk (Spec.map (CommRingCat.ofHom φ)))).ι =
      pullback.fst (Spec.map (CommRingCat.ofHom (geometricStalkStructureMap φ)))
        (Scheme.puncturedSpectrumOpen R).ι
  rw [Category.assoc, Scheme.isoOfEq_hom_ι, pullbackRestrictIsoRestrict_hom_ι]

end EtaleFundamentalGroups.StrictHenselian
