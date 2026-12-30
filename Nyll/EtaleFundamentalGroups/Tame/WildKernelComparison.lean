/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationClosureWildInertia
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Spectrum.Maximal.Defs

/-! # The tame projection kernel under changes of coefficients and separable closure -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

namespace EtaleFundamentalGroups.Tame

universe u

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]

/-- Changing the field over which the same smooth curve pair is presented
does not change the kernel on its original etale fundamental group. All
normalization rings and actions come from the same generic source and open
immersion; the coefficient map supplies only the local DVR proof. -/
theorem tameProjection_ker_change_coefficients
    {k' : Type u} [Field k']
    (c' : X ⟶ Spec (.of k')) [SmoothOfRelativeDimension 1 c']
    {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U) :
    (tameProjection c j x).toMonoidHom.ker =
      (tameProjection c' j x).toMonoidHom.ker := rfl

section PositiveCharacteristic

attribute [local instance] Inertia.normalizationCommAlgGaloisAction

/-- Native boundary wild inertia is killed at the same supplied separable
closure. The actual closure equivalence and its original fibre comparison
transport the defining wild kernel; no change of the original field-source
map or unproved compatibility of wild inertia is used. -/
theorem tameProjection_boundaryWild_eq_one
    (r : ℕ) [Fact r.Prime] [CharP k r]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (x : X) (hx : IsClosed ({x} : Set X)) (hboundary : x ∉ Set.range j) :
    let F := U.functionField
    let p := U.fromSpecStalk (genericPoint U)
    let A := X.presheaf.stalk x
    let _ : IsDiscreteValuationRing A :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
    let _ : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) x
    let _ : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) x
    let _ : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
    let _ : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (SchemeTheory.normalizationCommAlgCat A Ω)) [Q.IsMaximal]
      (σ : Inertia.actualNormalizationWildSubgroup A F Ω Q),
      tameProjection c j (ξ F Ω ≫ p)
        (fieldSourceAbsoluteGaloisHom F Ω p σ.val.val) = 1 := by
  intro F p A hDVR algAF fracAF algAΩ towerAFΩ Q hQ σ
  let : Algebra k A := NeronModelInfra.stalkAlgebra c x
  have : CharP (IsLocalRing.ResidueField A) r :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue A).comp (algebraMap k A)).injective r
  let Ω₀ := SeparableClosure F
  let : Algebra A Ω₀ := ((algebraMap F Ω₀).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω₀ := IsScalarTower.of_algebraMap_eq' rfl
  let e := IsSepClosure.equiv F Ω₀ Ω
  let eN : SchemeTheory.normalizationCommAlgCat A Ω₀ ≃ₐ[A]
      SchemeTheory.normalizationCommAlgCat A Ω := (e.restrictScalars A).mapIntegralClosure
  let Q₀ : Ideal (SchemeTheory.normalizationCommAlgCat A Ω₀) := Q.comap eN.toRingHom
  have : Q₀.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective eN.toRingHom eN.surjective
  have hσ : σ.val.val ∈
      ((Inertia.actualNormalizationWildSubgroup A F Ω₀ Q₀).map
        (Inertia.actualNormalizationInertiaInclusion A F Ω₀ Q₀).hom').map
          (AlgEquiv.autCongr e).toMonoidHom := by
    rw [Inertia.normalizationWild_map_autCongr A F Ω₀ Ω r e Q]
    exact ⟨σ.val, σ.property, rfl⟩
  obtain ⟨a, ⟨τ, hτ, rfl⟩, ha⟩ := hσ
  have hmem : fieldSourceAbsoluteGaloisHom F Ω₀ p τ.val ∈
      normalizationWildImageAt k F Ω₀ c j p x hx := by
    change _ ∈ ⨆ P : MaximalSpectrum (SchemeTheory.normalizationCommAlgCat A Ω₀),
      let _ : P.asIdeal.IsMaximal := P.isMaximal
      (Inertia.actualNormalizationWildSubgroup A F Ω₀ P.asIdeal).map
        ((fieldSourceAbsoluteGaloisHom F Ω₀ p).toMonoidHom.comp
          (Inertia.actualNormalizationInertiaInclusion A F Ω₀ P.asIdeal).hom')
    exact (le_iSup (fun P : MaximalSpectrum (SchemeTheory.normalizationCommAlgCat A Ω₀) =>
      let _ : P.asIdeal.IsMaximal := P.isMaximal
      (Inertia.actualNormalizationWildSubgroup A F Ω₀ P.asIdeal).map
        ((fieldSourceAbsoluteGaloisHom F Ω₀ p).toMonoidHom.comp
          (Inertia.actualNormalizationInertiaInclusion A F Ω₀ P.asIdeal).hom'))
        ⟨Q₀, inferInstance⟩) ⟨τ, hτ, rfl⟩
  have hkill : tameProjection c j (ξ F Ω₀ ≫ p)
      (fieldSourceAbsoluteGaloisHom F Ω₀ p τ.val) = 1 := by
    change fieldSourceAbsoluteGaloisHom F Ω₀ p τ.val ∈
      (tameProjection c j (ξ F Ω₀ ≫ p)).toMonoidHom.ker
    rw [tameProjection_ker]
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_normalClosure ⟨x, hx, hboundary, hmem⟩)
  have h := tameBasepointChange_projection c j (fieldSourceClosureFiberIso p e)
    (fieldSourceAbsoluteGaloisHom F Ω₀ p τ.val)
  change tameBasepointChange c j (fieldSourceClosureFiberIso p e)
      (tameProjection c j (ξ F Ω₀ ≫ p) (fieldSourceAbsoluteGaloisHom F Ω₀ p τ.val)) =
    tameProjection c j (ξ F Ω ≫ p)
      (fieldSourceClosureGroupEquiv p e (fieldSourceAbsoluteGaloisHom F Ω₀ p τ.val)) at h
  rw [hkill, map_one] at h
  have hE := fieldSourceClosureGroupEquiv_galois p e
    ((Inertia.actualNormalizationInertiaInclusion A F Ω₀ Q₀).hom' τ)
  have hσ := congrArg (fieldSourceAbsoluteGaloisHom F Ω p) ha
  exact (congrArg (tameProjection c j (ξ F Ω ≫ p))
    (hE.trans hσ)).symm.trans h.symm

/-- At any supplied separable closure of the original function field,
the same native tame projection has exactly the original boundary-wild
kernel. The comparison uses the actual closure and fibre maps. -/
theorem tameProjection_ker_of_sepClosure
    (r : ℕ) [Fact r.Prime] [CharP k r]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω] :
    (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker =
      boundaryWildKernel k U.functionField Ω c j (U.fromSpecStalk (genericPoint U)) := by
  let F := U.functionField
  let p := U.fromSpecStalk (genericPoint U)
  change (tameProjection c j (ξ F Ω ≫ p)).toMonoidHom.ker =
    boundaryWildKernel k F Ω c j p
  let Ω₀ := SeparableClosure F
  let e := IsSepClosure.equiv F Ω₀ Ω
  let E := fieldSourceClosureGroupEquiv p e
  let q := (boundaryWildProjection k F Ω c j p).comp
    (ContinuousMonoidHom.ofClass E)
  have hq : boundaryWildKernel k F Ω₀ c j p ≤ q.toMonoidHom.ker := by
    apply (boundaryWildKernel_le_ker_iff k F Ω₀ c j p q).mpr
    intro x hx hb
    let A := X.presheaf.stalk x
    have : IsDiscreteValuationRing A :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
    let : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) x
    have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) x
    let : Algebra A Ω₀ := ((algebraMap F Ω₀).comp (algebraMap A F)).toAlgebra
    have : IsScalarTower A F Ω₀ := IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
    have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra k A := NeronModelInfra.stalkAlgebra c x
    have : CharP (IsLocalRing.ResidueField A) r :=
      charP_of_injective_ringHom
        ((IsLocalRing.residue A).comp (algebraMap k A)).injective r
    have hle : normalizationWildImageAt k F Ω₀ c j p x hx ≤ q.toMonoidHom.ker := by
      change (⨆ Q : MaximalSpectrum (SchemeTheory.normalizationCommAlgCat A Ω₀),
        let _ : Q.asIdeal.IsMaximal := Q.isMaximal
        (Inertia.actualNormalizationWildSubgroup A F Ω₀ Q.asIdeal).map
          ((fieldSourceAbsoluteGaloisHom F Ω₀ p).toMonoidHom.comp
            (Inertia.actualNormalizationInertiaInclusion A F Ω₀ Q.asIdeal).hom')) ≤ _
      apply iSup_le
      intro Q
      have : Q.asIdeal.IsMaximal := Q.isMaximal
      rintro _ ⟨σ, hσ, rfl⟩
      let eN : SchemeTheory.normalizationCommAlgCat A Ω₀ ≃ₐ[A]
          SchemeTheory.normalizationCommAlgCat A Ω :=
        (e.restrictScalars A).mapIntegralClosure
      let Q' := Q.asIdeal.map eN.toRingHom
      have : Q'.IsMaximal :=
        (Ideal.isMaximal_map_iff_of_bijective eN.toRingHom eN.bijective).mpr Q.isMaximal
      have hQ' : Q'.comap eN.toRingHom = Q.asIdeal :=
        Ideal.comap_map_of_bijective eN.toRingHom eN.bijective (I := Q.asIdeal)
      have hW := Inertia.normalizationWild_map_autCongr A F Ω₀ Ω r e Q'
      have : (Q'.comap eN.toRingHom).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective eN.toRingHom eN.surjective
      change ((Inertia.actualNormalizationWildSubgroup A F Ω₀
        (Q'.comap eN.toRingHom)).map
          (Inertia.actualNormalizationInertiaInclusion A F Ω₀
            (Q'.comap eN.toRingHom)).hom').map (AlgEquiv.autCongr e).toMonoidHom = _ at hW
      have hsource := congrArg
        (fun P : MaximalSpectrum (SchemeTheory.normalizationCommAlgCat A Ω₀) =>
          let _ : P.asIdeal.IsMaximal := P.isMaximal
          ((Inertia.actualNormalizationWildSubgroup A F Ω₀ P.asIdeal).map
            (Inertia.actualNormalizationInertiaInclusion A F Ω₀ P.asIdeal).hom').map
              (AlgEquiv.autCongr e).toMonoidHom)
        (show (⟨Q'.comap eN.toRingHom, inferInstance⟩ :
          MaximalSpectrum (SchemeTheory.normalizationCommAlgCat A Ω₀)) = Q from
            MaximalSpectrum.ext hQ')
      have hσ' : AlgEquiv.autCongr e σ.val ∈
          (Inertia.actualNormalizationWildSubgroup A F Ω Q').map
            (Inertia.actualNormalizationInertiaInclusion A F Ω Q').hom' := by
        exact (hsource.symm.trans hW) ▸ ⟨σ.val, ⟨σ, hσ, rfl⟩, rfl⟩
      obtain ⟨τ, hτ, hτeq⟩ := hσ'
      have hmem : fieldSourceAbsoluteGaloisHom F Ω p τ.val ∈
          normalizationWildImageAt k F Ω c j p x hx := by
        exact (le_iSup (fun P : MaximalSpectrum (SchemeTheory.normalizationCommAlgCat A Ω) =>
          let _ : P.asIdeal.IsMaximal := P.isMaximal
          (Inertia.actualNormalizationWildSubgroup A F Ω P.asIdeal).map
            ((fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.comp
              (Inertia.actualNormalizationInertiaInclusion A F Ω P.asIdeal).hom'))
            ⟨Q', inferInstance⟩) ⟨τ, hτ, rfl⟩
      change boundaryWildProjection k F Ω c j p
        (E (fieldSourceAbsoluteGaloisHom F Ω₀ p σ.val)) = 1
      have hE := fieldSourceClosureGroupEquiv_galois p e σ.val
      have hτnative := congrArg (fieldSourceAbsoluteGaloisHom F Ω p) hτeq
      refine (congrArg (boundaryWildProjection k F Ω c j p)
        (hE.trans hτnative.symm)).trans ?_
      change fieldSourceAbsoluteGaloisHom F Ω p τ.val ∈
        (boundaryWildProjection k F Ω c j p).toMonoidHom.ker
      rw [boundaryWildProjection_ker]
      exact Subgroup.le_topologicalClosure _
        (Subgroup.subset_normalClosure ⟨x, hx, hb, hmem⟩)
    exact hle
  apply le_antisymm
  · intro γ hγ
    let γ₀ := E.symm γ
    have ht : tameProjection c j (ξ F Ω₀ ≫ p) γ₀ = 1 := by
      apply (tameBasepointChange c j (fieldSourceClosureFiberIso p e)).injective
      rw [map_one, tameBasepointChange_projection]
      change tameProjection c j (ξ F Ω ≫ p) (E (E.symm γ)) = 1
      exact (congrArg (tameProjection c j (ξ F Ω ≫ p))
        (E.apply_symm_apply γ)).trans hγ
    have hγ₀ : γ₀ ∈ boundaryWildKernel k F Ω₀ c j p := by
      rw [← tameProjection_ker c j]
      exact ht
    have h := hq hγ₀
    change boundaryWildProjection k F Ω c j p (E (E.symm γ)) = 1 at h
    rw [← boundaryWildProjection_ker k F Ω c j p]
    exact (congrArg (boundaryWildProjection k F Ω c j p)
      (E.apply_symm_apply γ)).symm.trans h
  · apply (boundaryWildKernel_le_ker_iff k F Ω c j p
      (tameProjection c j (ξ F Ω ≫ p))).mpr
    intro x hx hb
    let A := X.presheaf.stalk x
    have : IsDiscreteValuationRing A :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
    let : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) x
    have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) x
    let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
    have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
    have hle : normalizationWildImageAt k F Ω c j p x hx ≤
        (tameProjection c j (ξ F Ω ≫ p)).toMonoidHom.ker := by
      change (⨆ Q : MaximalSpectrum (SchemeTheory.normalizationCommAlgCat A Ω),
        let _ : Q.asIdeal.IsMaximal := Q.isMaximal
        (Inertia.actualNormalizationWildSubgroup A F Ω Q.asIdeal).map
          ((fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.comp
            (Inertia.actualNormalizationInertiaInclusion A F Ω Q.asIdeal).hom')) ≤ _
      apply iSup_le
      intro Q
      have : Q.asIdeal.IsMaximal := Q.isMaximal
      rintro _ ⟨σ, hσ, rfl⟩
      exact tameProjection_boundaryWild_eq_one c j r Ω x hx hb Q.asIdeal ⟨σ, hσ⟩
    exact hle

end PositiveCharacteristic

end EtaleFundamentalGroups.Tame
