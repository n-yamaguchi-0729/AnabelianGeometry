/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.ConnectedCoverCuspRanges
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspPowerCoefficientRecognition
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundaryClassIndependence
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveFiniteExtension
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RetainedCoverCoefficientTransport

/-! # Independent cusp classes in retained abelian geometric covers -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia AnabelianGeometry.CuspidalInertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower

local instance retainedAbelianizationTDS (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

/-- All geometric conjugates of a nonzero cusp class that lie on an abelian
cover give independent classes, indexed by the retained cusp double cosets. -/
theorem retainedCover_cuspClasses_linearCombination_injective
    {κ : Type} [Field κ] [CharZero κ] [IsAlgClosed κ]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
    [IsLocallyNoetherian U] [ConnectedSpace U] [CompactSpace U]
    [Algebra κ U.functionField] [IsCurveOver κ U.functionField]
    [Algebra.EssFiniteType κ U.functionField]
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    [Algebra κ Ω] [IsScalarTower κ U.functionField Ω]
    (M : CurveModel κ U.functionField)
    (jU : U ⟶ M.C) [IsOpenImmersion jU] [QuasiCompact jU] [QuasiSeparated jU]
    (hjU : DenseRange jU)
    (hfield : algebraMap U.functionField U.functionField =
      (jU.functionFieldMap hjU).comp M.ffEquiv.toRingHom)
    (Qfamily : ∀ s : M.openBoundaryPlaces jU,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
    [∀ s, (Qfamily s).IsMaximal]
    (p : ℕ) [Fact p.Prime]
    {Q : Type 1} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Q)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2)) [hH : (H : Subgroup (MaxSolvQuot Q 2)).Normal]
    (hfirst : topDerivedTop Q 1 ≤ (H : Subgroup _).comap (toMaxSolvQuot Q 2))
    (s s₀ : M.openBoundaryPlaces jU) (hs₀ : s₀ ≠ s) :
    let G := MaxSolvQuot Q 2
    let m := (continuousToMaxSolvQuot Q 2).comp π
    let I := (genericPlaceInertia U s.val (Qfamily s)).map m.toMonoidHom
    let T := DoubleCoset.Quotient ((H : Subgroup G) : Set G) (I : Set G)
    let : TotallyDisconnectedSpace G :=
      ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
        (topDerivedTop Q 2) (topDerivedTop_isClosedInst (G := Q) (m := 2))
    let gP := metabelian_hasPGroupOpenNormalBasis Q p hπ.hasOpenNormalBasisInClass
    let : CompactSpace (H : Subgroup G) := isCompact_iff_compactSpace.mp H.isClosed.isCompact
    let : Module ℤ_[p] (Additive (TopologicalAbelianization (H : Subgroup G))) :=
      abelianProPModule p (cuspCoverAbelianization_hasOpenNormalBasis gP H)
    ∀ [Finite T] (x : G) (hx : x ∈ H) (_hxI : x ∈ I)
      (_hxA : TopologicalAbelianization.mk G x ≠ 1) (hc : ∀ i ∈ I, Commute i x),
      Function.Injective (Finsupp.linearCombination ℤ_[p] (fun t : T =>
        Additive.ofMul (abelianCoverCuspClass (H : Subgroup G) I x hx hc t))) := by
  classical
  intro G m I T hGdisc gP hCompact hModule hT x hx hxI hxA hc
  let y := U.genericExtensionMorphism Ω
  let Δ := π₁ᵉᵗ(y)
  let H₀ := proPMetabelianCoverPreimage π H
  let I₀ := genericPlaceInertia U s.val (Qfamily s)
  have hm : Function.Surjective m :=
    (continuousToMaxSolvQuot_surjective Q 2).comp hπ.surjective_π
  have : (H₀ : Subgroup Δ).Normal := inferInstanceAs
    (((H : Subgroup G).comap m.toMonoidHom).Normal)
  obtain ⟨W, hW, w, hw⟩ :=
    exists_connected_object_point_stabilizer_eq_any_universe (fiber y) H₀
  let : IsConnected W := hW
  have hGalois : IsGalois W := isGalois_of_stabilizer_normal (fiber y) W w
    (hw.symm ▸ inferInstanceAs ((H₀ : Subgroup Δ).Normal))
  let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let K := U.functionField
  let L := W.left.functionField
  let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
  let : FiniteDimensional K L := finiteDimensional_functionField_of_finiteEtale_isConnected W
  let : Algebra.IsSeparable K L := isSeparable_functionField_of_finiteEtale_isConnected W
  let g := fiberObjEquivHom y W w
  let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
  let : Algebra L Ω := j.toRingHom.toAlgebra
  let : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a =>
    (j.commutes a).symm)
  let : IsSepClosure L Ω := ⟨IsSepClosure.sep_closed K,
    Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
  let z := W.left.genericExtensionMorphism Ω
  have hz : z ≫ W.hom = y := finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
  let f := pointedFundamentalGroupHom W.hom z y hz
  have hw' : (fiberObjEquivHom y W).symm (Over.homMk z hz) = w := by
    apply (fiberObjEquivHom y W).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    exact finiteEtaleGenericHomFunctionFieldAlgHom_spec W g
  have hr : f.toMonoidHom.range = (H₀ : Subgroup Δ) :=
    (pointedFundamentalGroupHom_range_eq_stabilizer W z y hz).trans (by rw [hw', hw])
  let e₀ := ContinuousMulEquiv.ofBijectiveCompactToT2
    (f.toMonoidHom.codRestrict (H₀ : Subgroup Δ) (fun a => hr ▸ ⟨a, rfl⟩))
    (f.continuous.subtype_mk _)
    ⟨fun a b h => pointedFundamentalGroupHom_injective W z y hz (congrArg Subtype.val h),
      fun a => by
        have ha : (a : Δ) ∈ f.toMonoidHom.range := hr.symm ▸ a.property
        obtain ⟨b, hb⟩ := ha
        exact ⟨b, Subtype.ext hb⟩⟩
  let E := retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst e₀
    (ContinuousMulEquiv.refl (H : Subgroup G))
  let B := AbelianProPQuotient p π₁ᵉᵗ(z)
  let B' := TopologicalAbelianization (H : Subgroup G)
  let E' := continuousHom_padicLinearMap p
    (cuspCoverAbelianization_hasOpenNormalBasis gP H)
    (AbelianProPQuotient.hasOpenNormalBasisInClass p π₁ᵉᵗ(z))
    (ContinuousMonoidHom.toContinuousMonoidHom E.symm)
  let b (t : T) : B' := abelianCoverCuspClass (H : Subgroup G) I x hx hc t
  let a (t : T) : B := E.symm (b t)
  let : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
  let : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsCurveOver κ L := IsCurveOver.of_finite_extension κ K L
  let : IsScalarTower κ L Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r =>
    (IsScalarTower.algebraMap_apply κ K Ω r).trans (j.commutes (algebraMap κ K r)).symm)
  let : IsFiniteEtale (show W.left ⟶ U from W.hom) := W.prop
  let : CompactSpace W.left :=
    QuasiCompact.compactSpace_of_compactSpace (show W.left ⟶ U from W.hom)
  obtain ⟨Mc, jW, hopen, hjW, hcover, _, hcoords⟩ :=
    connectedCover_abelianized_cuspCoordinates_with_base M jU hjU hfield Qfamily W w
  let : IsOpenImmersion jW := hopen
  have hQc (r : Mc.openBoundaryPlaces jW) :
      ∃ Qc : Ideal (normalizationCommAlgCat r.val.toValuationSubring Ω), Qc.IsMaximal := by
    let : Nontrivial (normalizationCommAlgCat r.val.toValuationSubring Ω) :=
      (inferInstance : Nontrivial (integralClosure r.val.toValuationSubring Ω))
    exact Ideal.exists_maximal _
  choose Qc hQc using hQc
  let : ∀ r, (Qc r).IsMaximal := hQc
  obtain ⟨label, _, hrestrict, hdist, hline, _⟩ := hcoords Qc hQc
  let q := absoluteGenericGaloisToFundamentalGroup U Ω
  have hmq : Function.Surjective (m ∘ q) :=
    hm.comp (absoluteGenericGaloisToFundamentalGroup_surjective U Ω)
  have hrep (t : T) : ∃ σ : Gal(Ω/K), DoubleCoset.mk (H : Subgroup G) I (m (q σ)) = t := by
    obtain ⟨g', rfl⟩ := Quotient.exists_rep t
    obtain ⟨σ, hσ⟩ := hmq g'
    exact ⟨σ, congrArg (DoubleCoset.mk (H : Subgroup G) I) hσ⟩
  choose σ hσ using hrep
  let coord : T ↪ Mc.openBoundaryPlaces jW :=
    ⟨fun t => label s (σ t), fun t u h => by
      have he := hdist hGalois s (σ t) (σ u) h
      rw [hw] at he
      let D := retainedCoverDoubleCosetEquiv m.toMonoidHom hm (H : Subgroup G) I₀
      exact (hσ t).symm.trans ((congrArg D he).trans (hσ u))⟩
  have hv₀ : label s₀ 1 ∉ Set.range coord := by
    rintro ⟨t, ht⟩
    apply hs₀
    apply Subtype.ext
    exact (hrestrict s₀ 1).symm.trans
      ((congrArg (fun r : Mc.openBoundaryPlaces jW => r.val.restrict K) ht).symm.trans
        (hrestrict s (σ t)))
  obtain ⟨x₀, hx₀, hx₀m⟩ := hxI
  change m x₀ = x at hx₀m
  have ha (t : T) :
      a t ≠ 1 ∧ a t ∈ (primaryQuotientMap p
        (boundaryPlaceInertiaHom Mc jW hjW hcover Qc (coord t))).toMonoidHom.range := by
    let v := q (σ t) * x₀ * (q (σ t))⁻¹
    have hv : m v ∈ H := by
      change m (q (σ t) * x₀ * (q (σ t))⁻¹) ∈ H
      rw [map_mul, map_mul, map_inv, hx₀m]
      exact hH.conj_mem x hx (m (q (σ t)))
    obtain ⟨v', hv'⟩ := hr.symm ▸ (show v ∈ (H₀ : Subgroup Δ) from hv)
    change f v' = v at hv'
    have hab : E (AbelianProPQuotient.mk p π₁ᵉᵗ(z) v') = b t := by
      dsimp only [E, b]
      rw [retainedCoverCoefficientEquivOfIdentifications_apply_mk]
      rw [← hσ t]
      change TopologicalAbelianization.mk (H : Subgroup G) _ =
        TopologicalAbelianization.mk (H : Subgroup G) _
      apply congrArg (TopologicalAbelianization.mk (H : Subgroup G))
      apply Subtype.ext
      change m (f v') = m (q (σ t)) * x * (m (q (σ t)))⁻¹
      rw [hv', show v = q (σ t) * x₀ * (q (σ t))⁻¹ from rfl,
        map_mul, map_mul, map_inv, hx₀m]
    have hae : a t = AbelianProPQuotient.mk p π₁ᵉᵗ(z) v' :=
      E.injective ((E.apply_symm_apply _).trans hab.symm)
    constructor
    · intro h
      apply hxA
      have he : b t = 1 := (E.apply_symm_apply (b t)).symm.trans
        ((congrArg E h).trans E.map_one)
      have hp := congrArg
        (TopologicalAbelianization.map (ContinuousMonoidHom.subtype (H : Subgroup G))) he
      dsimp only [b] at hp
      rw [← hσ t] at hp
      change TopologicalAbelianization.mk G
          (m (q (σ t)) * x * (m (q (σ t)))⁻¹) = 1 at hp
      rw [map_mul, map_mul, map_inv, mul_comm (TopologicalAbelianization.mk G _),
        mul_inv_cancel_right] at hp
      exact hp
    · rw [hae]
      let D : Subgroup (TopologicalAbelianization π₁ᵉᵗ(z)) :=
        (boundaryPlaceInertiaHom Mc jW hjW hcover Qc (coord t)).toMonoidHom.range
      have hmem : TopologicalAbelianization.mk π₁ᵉᵗ(z) v' ∈ D := by
        have heq : TopologicalAbelianization.mk π₁ᵉᵗ(z) ''
            {g | f g ∈ I₀.map (MulAut.conj (q (σ t))).toMonoidHom} =
            (D : Set (TopologicalAbelianization π₁ᵉᵗ(z))) := hline s (σ t)
        change TopologicalAbelianization.mk π₁ᵉᵗ(z) v' ∈ (D : Set _)
        rw [← heq]
        exact ⟨v', ⟨x₀, hx₀, hv'.symm⟩, rfl⟩
      obtain ⟨r, hr'⟩ := hmem
      refine ⟨QuotientGroup.mk' _ r, ?_⟩
      exact (primaryQuotientMap_apply_mk p
        (boundaryPlaceInertiaHom Mc jW hjW hcover Qc (coord t)) r).trans
        (congrArg (QuotientGroup.mk' _) hr')
  have hind := primary_boundary_linearCombination_injective
    Mc jW hjW hcover Qc p coord (label s₀ 1) hv₀ a
    (fun t => (ha t).1) (fun t => (ha t).2)
  intro v w hv
  apply hind
  have hE' (t : T) : E' (Additive.ofMul (b t)) = Additive.ofMul (a t) := rfl
  change Finsupp.linearCombination ℤ_[p] (fun t => Additive.ofMul (b t)) v =
    Finsupp.linearCombination ℤ_[p] (fun t => Additive.ofMul (b t)) w at hv
  simpa only [Finsupp.apply_linearCombination, Function.comp_def, hE'] using congrArg E' hv

end AnabelianGeometry.WeightFiltration
