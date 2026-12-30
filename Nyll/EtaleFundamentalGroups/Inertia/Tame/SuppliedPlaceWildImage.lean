/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.OriginalBoundarySourcePlaceInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointSourceWildInertia

/-! # The boundary wild image in a supplied place -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory
open CategoryTheory.PreGaloisCategory SchemeTheory EtaleFundamentalGroups.Inertia NeronModelInfra

namespace EtaleFundamentalGroups.Tame

universe u

attribute [local instance] Inertia.normalizationCommAlgGaloisAction
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring

variable (k F Ω : Type u) [Field k] [Field F] [Field Ω]
  [Algebra k F] [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]

/-- The original stalk wild images in a supplied generic field chart are
exactly the wild images of its actual closed-point source place. -/
theorem normalizationWildImageAt_eq_iSup_suppliedPlaceWild
    (hp : (p ≫ j) ≫ c = ξ k F) (r : ℕ) [Fact r.Prime] [CharP k r]
    (x : closedPoints C) :
    let _ : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
    let v := closedPointSourcePlace c (p ≫ j) hp x
    let _ : Algebra v.toValuationSubring Ω := Algebra.ofSubsemiring v.toValuationSubring
    let _ : IsScalarTower v.toValuationSubring F Ω := IsScalarTower.of_algebraMap_eq' rfl
    normalizationWildImageAt k F Ω c j p x.val (mem_closedPoints_iff.mp x.property) =
      ⨆ Q : MaximalSpectrum (normalizationCommAlgCat v.toValuationSubring Ω),
        let _ : Q.asIdeal.IsMaximal := Q.isMaximal
        (actualNormalizationWildSubgroup v.toValuationSubring F Ω Q.asIdeal).map
          ((fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.comp
            (actualNormalizationInertiaInclusion
                v.toValuationSubring F Ω Q.asIdeal).hom') := by
  intro algC v algRΩ towerR
  let A := C.presheaf.stalk x.val
  let R := v.toValuationSubring
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x.val
      (mem_closedPoints_iff.mp x.property)
  let : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) x.val
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) x.val
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let e := closedPointSourceStalkValuationEquiv c (p ≫ j) hp x
  let : Algebra A R := e.toRingHom.toAlgebra
  have : IsScalarTower A R Ω := IsScalarTower.of_algebraMap_eq fun a => by
    exact congrArg (algebraMap F Ω)
      (closedPointSourceStalkValuationEquiv_toField c (p ≫ j) hp x a).symm
  have : Algebra.IsIntegral A R := by
    constructor
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    exact isIntegral_algebraMap
  let eN := normalizationIntegralBaseRingEquiv A R Ω
  let : Algebra k A := stalkAlgebra c x.val
  have : CharP (IsLocalRing.ResidueField A) r :=
    charP_of_injective_ringHom ((IsLocalRing.residue A).comp (algebraMap k A)).injective r
  have : CharP (IsLocalRing.ResidueField R) r :=
    charP_of_injective_ringHom ((IsLocalRing.residue R).comp (algebraMap k R)).injective r
  let J := fieldSourceAbsoluteGaloisHom F Ω p
  let fA (Q : Ideal (normalizationCommAlgCat A Ω)) :
      (actualNormalizationInertiaGroup A F Ω Q).carrier →ₜ* Gal(Ω/F) :=
    ⟨(actualNormalizationInertiaInclusion A F Ω Q).hom', continuous_subtypeVal⟩
  let fR (Q : Ideal (normalizationCommAlgCat R Ω)) :
      (actualNormalizationInertiaGroup R F Ω Q).carrier →ₜ* Gal(Ω/F) :=
    ⟨(actualNormalizationInertiaInclusion R F Ω Q).hom', continuous_subtypeVal⟩
  let WA (Q : MaximalSpectrum (normalizationCommAlgCat A Ω)) :
      Subgroup (π₁ᵉᵗ(ξ F Ω ≫ p)) :=
    let _ : Q.asIdeal.IsMaximal := Q.isMaximal
    (actualNormalizationWildSubgroup A F Ω Q.asIdeal).map (J.comp (fA Q.asIdeal)).toMonoidHom
  let WR (Q : MaximalSpectrum (normalizationCommAlgCat R Ω)) :
      Subgroup (π₁ᵉᵗ(ξ F Ω ≫ p)) :=
    let _ : Q.asIdeal.IsMaximal := Q.isMaximal
    (actualNormalizationWildSubgroup R F Ω Q.asIdeal).map (J.comp (fR Q.asIdeal)).toMonoidHom
  change (⨆ Q, WA Q) = ⨆ Q, WR Q
  apply le_antisymm
  · apply iSup_le
    intro Q
    let _ : Q.asIdeal.IsMaximal := Q.isMaximal
    let Qv : Ideal (normalizationCommAlgCat R Ω) := Q.asIdeal.comap eN.toRingHom
    have hQv : Qv.IsMaximal := Ideal.comap_isMaximal_of_surjective eN.toRingHom eN.surjective
      (K := Q.asIdeal) (H := Q.isMaximal)
    have : Qv.IsMaximal := hQv
    have hI : (fA Q.asIdeal).toMonoidHom.range = (fR Qv).toMonoidHom.range := by
      change (Q.asIdeal.inertia Gal(Ω/F)).subtype.range = (Qv.inertia Gal(Ω/F)).subtype.range
      rw [Subgroup.range_subtype, Subgroup.range_subtype]
      have h := normalizationCommAlg_integralBase_inertia_comap
        (A := A) (B := R) (F := F) (L := F) (Ω := Ω) Q.asIdeal
      apply Subgroup.ext
      intro σ
      have he : σ.restrictScalars F = σ := by ext z; rfl
      have hh := congrArg (fun I : Subgroup Gal(Ω/F) => σ ∈ I) h
      change (σ.restrictScalars F ∈ Q.asIdeal.inertia Gal(Ω/F)) =
        (σ ∈ Qv.inertia Gal(Ω/F)) at hh
      rw [he] at hh
      exact hh.to_iff
    have hw := actualNormalizationWildSubgroup_map_eq_of_inertiaRange_eq
      A F Ω Q.asIdeal r R F Ω Qv (fA Q.asIdeal) (fR Qv) hI
    have he : WA Q = WR ⟨Qv, hQv⟩ := by
      change (actualNormalizationWildSubgroup A F Ω Q.asIdeal).map
          (J.toMonoidHom.comp (fA Q.asIdeal).toMonoidHom) =
        (actualNormalizationWildSubgroup R F Ω Qv).map (J.toMonoidHom.comp (fR Qv).toMonoidHom)
      rw [← Subgroup.map_map, ← Subgroup.map_map, hw]
    exact he.le.trans (le_iSup WR ⟨Qv, hQv⟩)
  · apply iSup_le
    intro Q
    let _ : Q.asIdeal.IsMaximal := Q.isMaximal
    obtain ⟨Qa, hQa, _, hw⟩ :=
      @exists_closedPointSourceNormalization_inertia_wild k F _ _ _ C _
        c _ (p ≫ j) _ _ hp r _ _ Ω _ _ _ _ x Q.asIdeal Q.isMaximal
    let _ : Qa.IsMaximal := hQa
    have he : WA ⟨Qa, hQa⟩ = WR Q := by
      change (actualNormalizationWildSubgroup A F Ω Qa).map
          (J.toMonoidHom.comp (fA Qa).toMonoidHom) =
        (actualNormalizationWildSubgroup R F Ω Q.asIdeal).map
          (J.toMonoidHom.comp (fR Q.asIdeal).toMonoidHom)
      rw [← Subgroup.map_map, ← Subgroup.map_map]
      exact congrArg (Subgroup.map J.toMonoidHom) hw
    exact he.ge.trans (le_iSup WA ⟨Qa, hQa⟩)

end EtaleFundamentalGroups.Tame
