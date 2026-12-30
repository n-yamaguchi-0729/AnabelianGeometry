module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Places.Ramification.GaloisBoundaryOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteNormalizationInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPrimeHeightOne

/-! # Boundary stabilizers and images of absolute inertia -/

public section

noncomputable section

namespace EtaleFundamentalGroups.Inertia

open AlgebraicCurve IsDedekindDomain

attribute [local instance] Place.instIsPrimeCenter Place.instIsFractionRingIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt

universe u

variable {k F L Ω : Type u} [Field k] [IsAlgClosed k] [Field F] [Field L] [Field Ω]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [IsCurveOver k F] [FiniteDimensional F L] [IsGalois F L]
  [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsSepClosure F Ω]
  (S : Set (Place k F))
  [∀ v : S, Algebra v.val.toValuationSubring Ω]
  [∀ v : S, IsScalarTower v.val.toValuationSubring F Ω]
  [∀ v : S, IsScalarTower v.val.toValuationSubring L Ω]

local instance boundaryAbsolutePlaceAction (v : S) :
    MulSemiringAction Gal(Ω/F) (integralClosure v.val.toValuationSubring Ω) :=
  IsIntegralClosure.MulSemiringAction v.val.toValuationSubring F Ω _

local instance boundaryFinitePlaceAction (v : S) :
    MulSemiringAction Gal(L/F) (Place.integralClosureAt L v.val) :=
  IsIntegralClosure.MulSemiringAction v.val.toValuationSubring F L _

/-- Contracting the originally selected absolute prime gives an extending
boundary point whose stabilizer is precisely the original finite inertia
image. -/
theorem exists_boundaryPlace_stabilizer_eq_absoluteInertia_image
    (v : S) (Q : Ideal (integralClosure v.val.toValuationSubring Ω)) [Q.IsMaximal] :
    ∃ w : Place.galoisPlacePreimage (L := L) S, w.val.restrict F = v.val ∧
      (Q.inertia Gal(Ω/F)).map (AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L) =
        MulAction.stabilizer Gal(L/F) w := by
  obtain ⟨P, hP⟩ :=
    exists_heightOneSpectrum_absoluteNormalizationPrimeContraction (L := L) v.val Q
  have hv : (Place.placeOfPrime P).restrict F = v.val := Place.restrict_placeOfPrime P
  let w : Place.galoisPlaceFiber (L := L) v.val := ⟨Place.placeOfPrime P, hv⟩
  have hmem : (Place.placeOfPrime P).restrict F ∈ S := hv.symm ▸ v.property
  let z : Place.galoisPlacePreimage (L := L) S := ⟨Place.placeOfPrime P, hmem⟩
  have hstab : MulAction.stabilizer Gal(L/F) w = MulAction.stabilizer Gal(L/F) z := by
    ext σ
    change σ • w = w ↔ σ • z = z
    constructor
    · intro h
      apply Subtype.ext
      exact congrArg (fun a : Place.galoisPlaceFiber (L := L) v.val => a.val) h
    · intro h
      apply Subtype.ext
      exact congrArg (fun a : Place.galoisPlacePreimage (L := L) S => a.val) h
  refine ⟨z, hv, ?_⟩
  rw [← hstab, Place.galoisPlaceFiber_stabilizer_eq_inertia]
  have hcenter : (Place.fiberCenter L v.val hv).asIdeal = P.asIdeal :=
    congrArg HeightOneSpectrum.asIdeal (Place.fiberCenter_placeOfPrime P)
  exact (absoluteNormalizationPrime_inertia_map_eq_contraction (L := L) Q).trans
    (congrArg (fun P : Ideal (Place.integralClosureAt L v.val) => P.inertia Gal(L/F))
      (hP.symm.trans hcenter.symm))

/-- In an abelian cover, the set of stabilizers of all extending boundary
points equals the set of images of the chosen original inertia subgroups. -/
theorem range_boundaryPlace_stabilizer_eq_absoluteInertia_image
    [IsMulCommutative Gal(L/F)]
    (Q : ∀ v : S, Ideal (integralClosure v.val.toValuationSubring Ω))
    [∀ v : S, (Q v).IsMaximal] :
    Set.range (fun v : S => ((Q v).inertia Gal(Ω/F)).map
      (AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L)) =
      Set.range (MulAction.stabilizer Gal(L/F) :
        Place.galoisPlacePreimage (L := L) S → Subgroup Gal(L/F)) := by
  let T := Place.galoisPlacePreimage (L := L) S
  let : SMulCommClass Gal(L/F) Gal(L/F) T := ⟨fun σ τ w => by
    rw [← mul_smul, ← mul_smul, mul_comm' σ τ]⟩
  ext H
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨w, _, hw⟩ := exists_boundaryPlace_stabilizer_eq_absoluteInertia_image
      (L := L) S v (Q v)
    exact ⟨w, hw.symm⟩
  · rintro ⟨w, rfl⟩
    let v : S := ⟨w.val.restrict F, w.property⟩
    obtain ⟨z, hz, hI⟩ := exists_boundaryPlace_stabilizer_eq_absoluteInertia_image
      (L := L) S v (Q v)
    have hrestrict : w.val.restrict F = z.val.restrict F := hz.symm
    obtain ⟨σ, hσ⟩ := Place.exists_algEquiv_smul_eq_of_restrict_eq z.val w.val hrestrict
    have hσ' : σ • z = w := Subtype.ext hσ
    refine ⟨v, hI.trans ?_⟩
    rw [← hσ', MulAction.stabilizer_smul_eq_right]

end EtaleFundamentalGroups.Inertia
