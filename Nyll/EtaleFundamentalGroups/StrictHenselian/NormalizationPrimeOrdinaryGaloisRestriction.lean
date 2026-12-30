/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrimeOrdinaryDecomposition
public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrimeOrdinaryFieldTower
public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationOrdinaryGenericGalois
public import Nyll.GaloisCohomology.Topology.GaloisRestrictionScalars
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Actual ordinary-generic Galois restriction has image original decomposition

The actual original-field map and ordinary fraction embedding form the proved
scalar tower. Restricting scalars along this tower identifies the ordinary
absolute Galois group with the original stabilizer of the normalization prime.
The identification uses the Krull topology on the original subgroup.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.StrictHenselian

open EtaleFundamentalGroups.Inertia
open scoped Pointwise

universe u v

attribute [local instance] normalizationInertiaImageAction

/-- The relative Galois group of the fraction field of the actual ordinary
henselization maps onto the original decomposition subgroup by literal
restriction of ambient automorphisms. -/
theorem ordinaryHenselizationAbsoluteGalois_restriction_range
    (A : Type u) (K : Type v) (L : Type u)
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L] [IsSepClosed L]
    (Q : Ideal (integralClosure A L)) [Q.IsPrime]
    (hQ : Q.under A = IsLocalRing.maximalIdeal A) :
    let : IsDomain (ordinaryHenselization A) :=
      geometricStalk_isDomain_of_normal (IsLocalRing.residue A)
    let : Algebra K (FractionRing (ordinaryHenselization A)) :=
      (ordinaryHenselizationFractionBaseMap A K).toAlgebra
    let : Algebra (FractionRing (ordinaryHenselization A)) L :=
      (ordinaryHenselizationFractionToNormalizationField A K L Q hQ).toAlgebra
    let : IsScalarTower K (FractionRing (ordinaryHenselization A)) L :=
      ordinaryHenselizationFractionField_isScalarTower A K L Q hQ
    (AlgEquiv.restrictScalarsHom K :
      Gal(L/FractionRing (ordinaryHenselization A)) →* Gal(L/K)).range =
        MulAction.stabilizer Gal(L/K) Q := by
  intro actualDomain actualBaseAlgebra actualAmbientAlgebra actualTower
  apply Subgroup.ext
  intro σ
  constructor
  · rintro ⟨τ, rfl⟩
    apply (ordinaryHenselizationFractionToNormalizationField_comp_eq_self_iff A K L Q hQ
      (AlgEquiv.restrictScalarsHom K τ)).mp
    apply RingHom.ext
    intro y
    exact τ.commutes y
  · intro hσ
    have hfixed :=
      (ordinaryHenselizationFractionToNormalizationField_comp_eq_self_iff A K L Q hQ σ).mpr hσ
    let τ : Gal(L/FractionRing (ordinaryHenselization A)) :=
      AlgEquiv.ofCommutes σ.toRingEquiv fun y => RingHom.congr_fun hfixed y
    refine ⟨τ, ?_⟩
    apply AlgEquiv.ext
    intro y
    rfl

/-- The relative Galois group of the actual ordinary fraction field is
canonically the original decomposition group. The forward comparison views
the same ambient automorphism over the ordinary fraction field. -/
def normalizationDecompositionOrdinaryFractionEquiv
    (A : Type u) (K : Type v) (L : Type u)
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L] [IsSepClosed L]
    (Q : Ideal (integralClosure A L)) [Q.IsPrime]
    (hQ : Q.under A = IsLocalRing.maximalIdeal A) :
    let : IsDomain (ordinaryHenselization A) :=
      geometricStalk_isDomain_of_normal (IsLocalRing.residue A)
    let E := FractionRing (ordinaryHenselization A)
    let : Algebra E L := (ordinaryHenselizationFractionToNormalizationField A K L Q hQ).toAlgebra
    (normalizationDecompositionGroup A K L Q).carrier ≃* Gal(L/E) := by
  intro actualDomain E actualAmbientAlgebra
  let : Algebra K E := (ordinaryHenselizationFractionBaseMap A K).toAlgebra
  have : IsScalarTower K E L := ordinaryHenselizationFractionField_isScalarTower A K L Q hQ
  let f := normalizationDecompositionOrdinaryFractionHom A K L Q hQ
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro d e h
    apply Subtype.ext
    apply AlgEquiv.ext
    intro z
    exact congrArg (fun τ : Gal(L/E) => τ z) h
  · intro τ
    let res : Gal(L/E) →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
    have hrange : res.range = MulAction.stabilizer Gal(L/K) Q :=
      ordinaryHenselizationAbsoluteGalois_restriction_range A K L Q hQ
    have hstab : res τ ∈ MulAction.stabilizer Gal(L/K) Q :=
      hrange ▸ (show res τ ∈ res.range from ⟨τ, rfl⟩)
    let d : (normalizationDecompositionGroup A K L Q).carrier := ⟨res τ, hstab⟩
    exact ⟨d, AlgEquiv.ext fun _ => rfl⟩

/-- The equivalence acts through the same original ambient field automorphism. -/
theorem normalizationDecompositionOrdinaryFractionEquiv_toRingHom
    (A : Type u) (K : Type v) (L : Type u)
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L] [IsSepClosed L]
    (Q : Ideal (integralClosure A L)) [Q.IsPrime]
    (hQ : Q.under A = IsLocalRing.maximalIdeal A) :
    let : IsDomain (ordinaryHenselization A) :=
      geometricStalk_isDomain_of_normal (IsLocalRing.residue A)
    let E := FractionRing (ordinaryHenselization A)
    let : Algebra E L := (ordinaryHenselizationFractionToNormalizationField A K L Q hQ).toAlgebra
    ∀ d : (normalizationDecompositionGroup A K L Q).carrier,
      (normalizationDecompositionOrdinaryFractionEquiv A K L Q hQ d).toRingHom =
        d.val.toRingHom := by
  intro actualDomain E actualAmbientAlgebra d
  rfl

/-- The literal comparison with the original decomposition subgroup
preserves the Krull topology in both directions. -/
theorem normalizationDecompositionOrdinaryFractionEquiv_isHomeomorph
    (A : Type u) (K : Type v) (L : Type u)
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L] [IsSepClosed L]
    (Q : Ideal (integralClosure A L)) [Q.IsPrime]
    (hQ : Q.under A = IsLocalRing.maximalIdeal A) :
    let : IsDomain (ordinaryHenselization A) :=
      geometricStalk_isDomain_of_normal (IsLocalRing.residue A)
    let E := FractionRing (ordinaryHenselization A)
    let : Algebra E L := (ordinaryHenselizationFractionToNormalizationField A K L Q hQ).toAlgebra
    let D := MulAction.stabilizer Gal(L/K) Q
    IsHomeomorph (fun d : D => normalizationDecompositionOrdinaryFractionEquiv A K L Q hQ d) := by
  intro actualDomain E actualAmbientAlgebra D
  let : Algebra K E := (ordinaryHenselizationFractionBaseMap A K).toAlgebra
  have : IsScalarTower K E L := ordinaryHenselizationFractionField_isScalarTower A K L Q hQ
  have : IsSepClosure E L := ordinaryHenselizationFractionField_isSepClosure A K L Q hQ
  let e : D ≃* Gal(L/E) := normalizationDecompositionOrdinaryFractionEquiv A K L Q hQ
  have hval : (fun τ : Gal(L/E) => (e.symm τ).val) = AlgEquiv.restrictScalarsHom K := by
    funext τ
    apply AlgEquiv.ext
    intro z
    have hz := RingHom.congr_fun
      (normalizationDecompositionOrdinaryFractionEquiv_toRingHom A K L Q hQ (e.symm τ)) z
    exact hz.symm.trans (congrArg (fun σ : Gal(L/E) => σ z) (e.apply_symm_apply τ))
  have hinv : Continuous e.symm := by
    have hcont : Continuous (fun τ : Gal(L/E) => (e.symm τ).val) := by
      rw [hval]
      exact InfiniteGalois.restrictScalarsHom_continuous K E L
    exact Continuous.subtype_mk hcont (fun τ => (e.symm τ).property)
  have h : IsHomeomorph e.symm :=
    isHomeomorph_iff_continuous_bijective.mpr ⟨hinv, e.symm.bijective⟩
  exact e.toEquiv.isHomeomorph_iff.mpr
    ⟨(e.symm.toEquiv.isHomeomorph_iff.mp h).2, hinv⟩

end EtaleFundamentalGroups.StrictHenselian
