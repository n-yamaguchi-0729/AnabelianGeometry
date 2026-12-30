/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointSourceWildInertia
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseContraction
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildQuotient
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Original boundary stalk inertia is actual source-place inertia

The exact original stalk-to-valuation-ring comparison transports the supplied normalization
prime. Its full inertia subgroup is unchanged in the same absolute Galois group. Passing
through the original field-source map gives actual nonabelian place inertia on the open
curve, in every characteristic. The ring-transport argument is the existing proof in
`closedPointSourceNormalizationInertia_image`, stopped before its finite-field abelian
ray-class conclusion.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory
open AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] normalizationCommAlgGaloisAction
attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

local instance sourcePlaceOpenDominant {X U : Scheme.{u}}
    [IsIntegral X] [IsIntegral U] (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

/-- Every original normalization prime at a compactification point determines
an actual prime over the corresponding source place, with exactly the same
full inertia image on the original open curve. No finite-field or abelian
hypothesis is imposed. -/
theorem exists_original_boundary_sourcePlace_inertia_image
    {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    [Algebra k U.functionField]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (hbase : (U.fromSpecStalk (genericPoint U) ≫ j) ≫ c =
      Spec.map (CommRingCat.ofHom (algebraMap k U.functionField)))
    {Ω : Type u} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    let p := U.fromSpecStalk (genericPoint U)
    let A := X.presheaf.stalk x.val
    let v := closedPointSourcePlace c (p ≫ j) hbase x
    let _ : Algebra A U.functionField := genericFieldSourceStalkAlgebra (p ≫ j) x.val
    let _ : IsFractionRing A U.functionField :=
      genericFieldSourceStalk_isFractionRing (p ≫ j) x.val
    let _ : Algebra A Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap A U.functionField)).toAlgebra
    let _ : IsScalarTower A U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra v.toValuationSubring Ω := Algebra.ofSubsemiring v.toValuationSubring
    let _ : IsScalarTower v.toValuationSubring U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal],
      ∃ Qv : Ideal (normalizationCommAlgCat v.toValuationSubring Ω),
        Qv.IsMaximal ∧
        (Q.inertia Gal(Ω/U.functionField)).map
            (fieldSourceAbsoluteGaloisHom U.functionField Ω p).toMonoidHom =
          genericPlaceInertia U v Qv := by
  intro sourceBaseAlgebra p A v algAF fracAF algAΩ towerAFΩ algRΩ towerRFΩ Q hQ
  let R := v.toValuationSubring
  let e := closedPointSourceStalkValuationEquiv c (p ≫ j) hbase x
  let : Algebra A R := e.toRingHom.toAlgebra
  have : IsScalarTower A R Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap U.functionField Ω (algebraMap A U.functionField a) =
      algebraMap U.functionField Ω (algebraMap R U.functionField (e a))
    exact congrArg (algebraMap U.functionField Ω)
      (closedPointSourceStalkValuationEquiv_toField c (p ≫ j) hbase x a).symm
  have : Algebra.IsIntegral A R := by
    constructor
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    exact isIntegral_algebraMap
  let eN := normalizationIntegralBaseRingEquiv A R Ω
  let Qv : Ideal (normalizationCommAlgCat R Ω) := Q.comap eN.toRingHom
  have hQv : Qv.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective eN.toRingHom eN.surjective (K := Q) (H := hQ)
  have hI : Q.inertia Gal(Ω/U.functionField) = Qv.inertia Gal(Ω/U.functionField) := by
    have h := normalizationCommAlg_integralBase_inertia_comap
      (A := A) (B := R) (F := U.functionField) (L := U.functionField) (Ω := Ω) Q
    apply Subgroup.ext
    intro σ
    have hσ : σ.restrictScalars U.functionField = σ := by ext z; rfl
    have hm := congrArg (fun H : Subgroup Gal(Ω/U.functionField) => σ ∈ H) h
    change (σ.restrictScalars U.functionField ∈ Q.inertia Gal(Ω/U.functionField)) =
      (σ ∈ Qv.inertia Gal(Ω/U.functionField)) at hm
    rw [hσ] at hm
    exact hm.to_iff
  refine ⟨Qv, hQv, ?_⟩
  rw [hI, genericPlaceInertia_eq_absoluteInertiaImage U v Qv,
    absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
  rfl

attribute [local instance]
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring

/-- At an original closed point, all native stalk wild images are exactly
all native wild images of its actual source-field place. Both directions
retain the original generic field, ambient closure, and field-source map. -/
theorem normalizationWildImageAt_eq_iSup_sourcePlaceWild
    {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    [Algebra k U.functionField]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (hbase : (U.fromSpecStalk (genericPoint U) ≫ j) ≫ c =
      Spec.map (CommRingCat.ofHom (algebraMap k U.functionField)))
    (r : ℕ) [Fact r.Prime] [CharP k r]
    {Ω : Type u} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    let p := U.fromSpecStalk (genericPoint U)
    let v := closedPointSourcePlace c (p ≫ j) hbase x
    let _ : Algebra v.toValuationSubring Ω := Algebra.ofSubsemiring v.toValuationSubring
    let _ : IsScalarTower v.toValuationSubring U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Tame.normalizationWildImageAt k U.functionField Ω c j p x.val
        (mem_closedPoints_iff.mp x.property) =
      ⨆ Qv : MaximalSpectrum (normalizationCommAlgCat v.toValuationSubring Ω),
        let _ : Qv.asIdeal.IsMaximal := Qv.isMaximal
        (actualNormalizationWildSubgroup v.toValuationSubring U.functionField Ω Qv.asIdeal).map
          ((fieldSourceAbsoluteGaloisHom U.functionField Ω p).toMonoidHom.comp
            (actualNormalizationInertiaInclusion
              v.toValuationSubring U.functionField Ω Qv.asIdeal).hom') := by
  intro sourceBase p v algRΩ towerRFΩ
  let K := U.functionField
  let A := X.presheaf.stalk x.val
  let R := v.toValuationSubring
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x.val
      (mem_closedPoints_iff.mp x.property)
  let : Algebra A K := genericFieldSourceStalkAlgebra (p ≫ j) x.val
  have : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (p ≫ j) x.val
  let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k A := NeronModelInfra.stalkAlgebra c x.val
  have : CharP (IsLocalRing.ResidueField A) r :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue A).comp (algebraMap k A)).injective r
  have : CharP (IsLocalRing.ResidueField R) r :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue R).comp (algebraMap k R)).injective r
  let q := fieldSourceAbsoluteGaloisHom K Ω p
  let fA (Q : Ideal (normalizationCommAlgCat A Ω)) :
      (actualNormalizationInertiaGroup A K Ω Q).carrier →ₜ* π₁ᵉᵗ(ξ K Ω ≫ p) :=
    { toMonoidHom := q.toMonoidHom.comp (actualNormalizationInertiaInclusion A K Ω Q).hom'
      continuous_toFun := q.continuous.comp continuous_subtypeVal }
  let fR (Qv : Ideal (normalizationCommAlgCat R Ω)) :
      (actualNormalizationInertiaGroup R K Ω Qv).carrier →ₜ* π₁ᵉᵗ(ξ K Ω ≫ p) :=
    { toMonoidHom := q.toMonoidHom.comp (actualNormalizationInertiaInclusion R K Ω Qv).hom'
      continuous_toFun := q.continuous.comp continuous_subtypeVal }
  have hA (Q : Ideal (normalizationCommAlgCat A Ω)) :
      (fA Q).toMonoidHom.range = (Q.inertia Gal(Ω/K)).map q.toMonoidHom := by
    change (q.toMonoidHom.comp (Q.inertia Gal(Ω/K)).subtype).range = _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hR (Qv : Ideal (normalizationCommAlgCat R Ω)) :
      (fR Qv).toMonoidHom.range = genericPlaceInertia U v Qv := by
    rw [genericPlaceInertia_eq_absoluteInertiaImage U v Qv,
      absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
    change (q.toMonoidHom.comp (Qv.inertia Gal(Ω/K)).subtype).range = _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    rfl
  let WA (Q : MaximalSpectrum (normalizationCommAlgCat A Ω)) :
      Subgroup π₁ᵉᵗ(ξ K Ω ≫ p) :=
    let _ : Q.asIdeal.IsMaximal := Q.isMaximal
    (actualNormalizationWildSubgroup A K Ω Q.asIdeal).map (fA Q.asIdeal).toMonoidHom
  let WR (Qv : MaximalSpectrum (normalizationCommAlgCat R Ω)) :
      Subgroup π₁ᵉᵗ(ξ K Ω ≫ p) :=
    let _ : Qv.asIdeal.IsMaximal := Qv.isMaximal
    (actualNormalizationWildSubgroup R K Ω Qv.asIdeal).map (fR Qv.asIdeal).toMonoidHom
  change (⨆ Q, WA Q) = ⨆ Qv, WR Qv
  apply le_antisymm
  · apply iSup_le
    intro Q
    have : Q.asIdeal.IsMaximal := Q.isMaximal
    have hsource := exists_original_boundary_sourcePlace_inertia_image c j hbase (Ω := Ω) x
    obtain ⟨Qv, hQv, hI⟩ := @hsource Q.asIdeal Q.isMaximal
    have : Qv.IsMaximal := hQv
    have hRange : (fA Q.asIdeal).toMonoidHom.range = (fR Qv).toMonoidHom.range := by
      rw [hA, hR]
      exact hI
    have hw : WA Q = WR ⟨Qv, hQv⟩ :=
      actualNormalizationWildSubgroup_map_eq_of_inertiaRange_eq
        A K Ω Q.asIdeal r R K Ω Qv (fA Q.asIdeal) (fR Qv) hRange
    exact hw.le.trans (le_iSup WR ⟨Qv, hQv⟩)
  · apply iSup_le
    intro Qv
    have : Qv.asIdeal.IsMaximal := Qv.isMaximal
    have hsource := exists_closedPointSourceNormalization_inertia_wild
      c (p ≫ j) hbase r Ω x
    obtain ⟨QA, hQA, _hI, hw⟩ := @hsource Qv.asIdeal Qv.isMaximal
    have : QA.IsMaximal := hQA
    have hwimage : WA ⟨QA, hQA⟩ = WR Qv := by
      have h := congrArg (fun H : Subgroup Gal(Ω/K) => H.map q.toMonoidHom) hw
      have hAmap := Subgroup.map_map (actualNormalizationWildSubgroup A K Ω QA)
        q.toMonoidHom (actualNormalizationInertiaInclusion A K Ω QA).hom'
      have hRmap := Subgroup.map_map (actualNormalizationWildSubgroup R K Ω Qv.asIdeal)
        q.toMonoidHom (actualNormalizationInertiaInclusion R K Ω Qv.asIdeal).hom'
      exact hAmap.symm.trans (h.trans hRmap)
    exact hwimage.ge.trans (le_iSup WA ⟨QA, hQA⟩)

end EtaleFundamentalGroups.Inertia
