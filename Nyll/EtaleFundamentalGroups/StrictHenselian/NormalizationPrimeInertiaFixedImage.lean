/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrime
public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrimeEmbedding
public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrimeInertia
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkHenselianMap
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkSpecializationHomExt
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian

/-!
# Original normalization inertia fixes the actual stalk image

The target is the literal prime localization of the original integral
closure. Its strict Henselian properties have already been constructed.
The original inertia element supplies an actual native local automorphism
with the proved base and residue squares, so the existing stalk rigidity
theorem fixes the constructed map. No fixed-image or comparison premise is
introduced; the reverse image and ambient fraction-field identifications
remain separate.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.StrictHenselian

open EtaleFundamentalGroups.Inertia

universe u v

attribute [local instance] normalizationInertiaImageAction

/-- Every original normalization inertia element fixes the actual
geometric-stalk map into the literal prime localization. -/
theorem normalizationPrimeInertia_comp_geometricStalkMap
    (A : Type u) (K : Type v) (L : Type u)
    [CommRing A] [IsDomain A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsGalois K L] [IsSepClosed L]
    (Q : Ideal (integralClosure A L)) [Q.IsPrime]
    (σ : Gal(L/K)) (hσ : σ ∈ Q.inertia Gal(L/K)) :
    let : HenselianLocalRing (Localization.AtPrime Q) :=
      (integralClosure_localizationAtPrime_strictHenselian A K L Q).1
    let : IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime Q)) :=
      (integralClosure_localizationAtPrime_strictHenselian A K L Q).2
    (normalizationPrimeInertiaRingEquiv A K L Q σ hσ).toRingHom.comp
        (geometricStalkToHenselian (integralClosurePrimeBaseMap A L Q)) =
      geometricStalkToHenselian (integralClosurePrimeBaseMap A L Q) := by
  intro actualHenselian actualSepClosed
  apply geometricStalk_ringHom_ext_of_structure_residue
    ((IsLocalRing.residue (Localization.AtPrime Q)).comp (integralClosurePrimeBaseMap A L Q))
    (IsLocalRing.residue (Localization.AtPrime Q))
  · rw [RingHom.comp_assoc, geometricStalkToHenselian_comp_structure,
      normalizationPrimeInertiaRingEquiv_comp_baseMap]
  · rw [← RingHom.comp_assoc, normalizationPrimeInertiaRingEquiv_comp_residue]

end EtaleFundamentalGroups.StrictHenselian
