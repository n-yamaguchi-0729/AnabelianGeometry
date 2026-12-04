/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointSourceRayInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseInertia
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Full and wild inertia at a closed point

At a closed point the stalk identifies with the valuation ring of its place
in the supplied generic field. Transport along this identification gives
the same full and wild inertia subgroups in the absolute Galois group.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] normalizationCommAlgGaloisAction

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (p : Spec (.of F) ⟶ X) [IsDominant p] [IsPreimmersion p]
  (hp : p ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F)))

attribute [local instance]
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring

/-- The specified prime over an actual source place comes from a prime of
its original curve stalk with exactly the same full and wild inertia in
the same absolute Galois group. Both equalities are derived from the
canonical stalk-to-valuation-ring map. -/
theorem exists_closedPointSourceNormalization_inertia_wild
    (r : ℕ) [Fact r.Prime] [CharP k r]
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
    (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    let A := X.presheaf.stalk x.val
    let v := closedPointSourcePlace c p hp x
    let _ : IsDiscreteValuationRing A :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x.val
        (mem_closedPoints_iff.mp x.property)
    let _ : Algebra A F := genericFieldSourceStalkAlgebra p x.val
    let _ : IsFractionRing A F := genericFieldSourceStalk_isFractionRing p x.val
    let _ : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
    let _ : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra v.toValuationSubring Ω := Algebra.ofSubsemiring v.toValuationSubring
    let _ : IsScalarTower v.toValuationSubring F Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsMaximal],
      ∃ (QA : Ideal (normalizationCommAlgCat A Ω)) (hQA : QA.IsMaximal),
        let _ : QA.IsMaximal := hQA
        QA.inertia Gal(Ω/F) = Q.inertia Gal(Ω/F) ∧
          (actualNormalizationWildSubgroup A F Ω QA).map
              (actualNormalizationInertiaInclusion A F Ω QA).hom' =
            (actualNormalizationWildSubgroup v.toValuationSubring F Ω Q).map
              (actualNormalizationInertiaInclusion v.toValuationSubring F Ω Q).hom' := by
  intro baseAlgebra A v hDVR algAF fracAF algAΩ towerAFΩ algRΩ towerRFΩ Q hQ
  let R := v.toValuationSubring
  let e := closedPointSourceStalkValuationEquiv c p hp x
  let : Algebra A R := e.toRingHom.toAlgebra
  have : IsScalarTower A R Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap F Ω (algebraMap A F a) =
      algebraMap F Ω (algebraMap R F (e a))
    exact congrArg (algebraMap F Ω)
      (closedPointSourceStalkValuationEquiv_toField c p hp x a).symm
  have : Algebra.IsIntegral A R := by
    constructor
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    exact isIntegral_algebraMap
  let eN : normalizationCommAlgCat R Ω ≃+* normalizationCommAlgCat A Ω :=
    normalizationIntegralBaseRingEquiv A R Ω
  let QA : Ideal (normalizationCommAlgCat A Ω) := Q.map eN.toRingHom
  have hQA : QA.IsMaximal := Ideal.map_isMaximal_of_equiv eN
  have : QA.IsMaximal := hQA
  have hQback : QA.comap eN.toRingHom = Q :=
    Ideal.comap_map_of_bijective eN.toRingHom eN.bijective
  have hI : QA.inertia Gal(Ω/F) = Q.inertia Gal(Ω/F) := by
    have hbase := normalizationCommAlg_integralBase_inertia_comap
      (A := A) (B := R) (F := F) (L := F) (Ω := Ω) QA
    change (QA.inertia Gal(Ω/F)).comap (AlgEquiv.restrictScalarsHom F) =
      (show Ideal (normalizationCommAlgCat R Ω) from QA.comap eN.toRingHom).inertia
        Gal(Ω/F) at hbase
    rw [hQback] at hbase
    apply Subgroup.ext
    intro σ
    have hσ : σ.restrictScalars F = σ := by ext z; rfl
    have h := congrArg (fun H : Subgroup Gal(Ω/F) => σ ∈ H) hbase
    change (σ.restrictScalars F ∈ QA.inertia Gal(Ω/F)) =
      (σ ∈ Q.inertia Gal(Ω/F)) at h
    rw [hσ] at h
    exact h.to_iff
  let : Algebra k A := NeronModelInfra.stalkAlgebra c x.val
  have : CharP (IsLocalRing.ResidueField A) r :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue A).comp (algebraMap k A)).injective r
  have : CharP (IsLocalRing.ResidueField R) r :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue R).comp (algebraMap k R)).injective r
  let : TopologicalSpace (actualNormalizationInertiaGroup A F Ω QA).carrier :=
    actualNormalizationInertiaGroup_topologicalSpace A F Ω QA
  let : TopologicalSpace (actualNormalizationInertiaGroup R F Ω Q).carrier :=
    actualNormalizationInertiaGroup_topologicalSpace R F Ω Q
  let iA : (actualNormalizationInertiaGroup A F Ω QA).carrier →ₜ* Gal(Ω/F) :=
    { toMonoidHom := (actualNormalizationInertiaInclusion A F Ω QA).hom'
      continuous_toFun := continuous_subtype_val }
  let iR : (actualNormalizationInertiaGroup R F Ω Q).carrier →ₜ* Gal(Ω/F) :=
    { toMonoidHom := (actualNormalizationInertiaInclusion R F Ω Q).hom'
      continuous_toFun := continuous_subtype_val }
  have hA : iA.toMonoidHom.range = QA.inertia Gal(Ω/F) := by
    apply Subgroup.ext
    intro σ
    constructor
    · rintro ⟨τ, rfl⟩
      exact τ.property
    · intro hσ
      exact ⟨⟨σ, hσ⟩, rfl⟩
  have hR : iR.toMonoidHom.range = Q.inertia Gal(Ω/F) := by
    apply Subgroup.ext
    intro σ
    constructor
    · rintro ⟨τ, rfl⟩
      exact τ.property
    · intro hσ
      exact ⟨⟨σ, hσ⟩, rfl⟩
  refine ⟨QA, hQA, hI, ?_⟩
  exact actualNormalizationWildSubgroup_map_eq_of_inertiaRange_eq
    A F Ω QA r R F Ω Q iA iR (hA.trans (hI.trans hR.symm))

end EtaleFundamentalGroups.Inertia
