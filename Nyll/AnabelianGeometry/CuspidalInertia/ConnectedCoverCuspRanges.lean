/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ConnectedCoverActualInertia
public import Nyll.EtaleFundamentalGroups.Inertia.AbsolutePrimeContractionOrbit
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPrimeHeightOne
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisSurjectivity
public import Nyll.EtaleFundamentalGroups.Inertia.InertiaConjugateImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPlaceConjugatePrime
public import Nyll.EtaleFundamentalGroups.Inertia.GenericLiftPointComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverInjectivity
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSquareBoundary
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverConstantField
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSquareFunctionField
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaAnyPrime
public import Nyll.AnabelianGeometry.CuspidalInertia.FiniteQuotientSeparation

/-! # Actual boundary ranges on every connected finite cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve IsDedekindDomain SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open AnabelianGeometry.WeightFiltration AnabelianGeometry.CuspidalInertia
open ProCGroups.Abelian
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

attribute [local instance]
  Place.instIsFractionRingIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  placeBaseAmbientAlgebra placeBaseAmbientTower
  extendingPlaceAmbientAlgebra extendingPlaceAmbientTower
  Place.placeOfPrimeAlgebra Place.placeOfPrimeIsScalarTower
  Place.placeOfPrimeIsLocalization finiteNormalizationPlaceAmbientTower
  originalPlaceNormalizationAction extendingPlaceNormalizationAction

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

attribute [local instance] placeConstantAmbientTower

/-- Contraction of two translated normalization primes on a pointed
geometric Galois cover identifies their double-coset labels. -/
theorem connectedCover_cuspDoubleCoset_eq_of_primeContraction
    {κ : Type} [Field κ] [IsAlgClosed κ]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
    [IsLocallyNoetherian U] [ConnectedSpace U]
    [Algebra κ U.functionField] [IsCurveOver κ U.functionField]
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (v : Place κ U.functionField)
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsMaximal]
    (W : FiniteEtale U) (hW : IsGalois W)
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : _root_.IsGalois K L := isGalois_functionField_of_isGalois_finiteEtale W hW
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := IsScalarTower.of_algHom j
    let q := absoluteGenericGaloisToFundamentalGroup U Ω
    let H := MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w
    let I := genericPlaceInertia U v Q
    ∀ σ τ : Gal(Ω/K),
      absoluteNormalizationPrimeContraction (A := v.toValuationSubring) (L := L) (Omega := Ω)
        (σ • (show Ideal (integralClosure v.toValuationSubring Ω) from Q)) =
      absoluteNormalizationPrimeContraction (A := v.toValuationSubring) (L := L) (Omega := Ω)
        (τ • (show Ideal (integralClosure v.toValuationSubring Ω) from Q)) →
      DoubleCoset.mk H I (q σ) = DoubleCoset.mk H I (q τ) := by
  intro hgal hint K L hKL hfinite hfieldGal g j hLΩ htower q H I σ τ heq
  let ξU := U.genericExtensionMorphism Ω
  let ρ := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom ξU W hW w
  have hρ : Function.Surjective ρ :=
    finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_surjective ξU W hW w
  have hρker : ρ.ker = H :=
    finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_ker ξU W hW w
  have hcomp : ρ.comp q = AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L := by
    apply MonoidHom.ext
    intro γ
    refine (finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_apply ξU W hW w
      (q γ)).trans ?_
    have h := finiteEtaleGenericHomFunctionFieldAlgHom_absoluteGenericGalois_rebased
      Ω W hW w γ
    dsimp only at h
    rw [genericPointLiftRebase_absoluteGenericFiberIso Ω _ W w] at h
    apply AlgEquiv.ext
    intro a
    apply j.injective
    exact (DFunLike.congr_fun h a).trans (AlgEquiv.restrictNormal_commutes γ L a).symm
  let : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
  let : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq' rfl
  let Q₀ : Ideal (integralClosure v.toValuationSubring Ω) := Q
  let : Q₀.IsMaximal := ‹Q.IsMaximal›
  obtain ⟨P, hP⟩ := exists_heightOneSpectrum_absoluteNormalizationPrimeContraction
    (L := L) v Q₀
  have hI : (Q₀.inertia Gal(Ω/K)).map q = I :=
    (genericPlaceInertia_eq_absoluteInertiaImage U v Q).symm
  let E := normalizationPlaceDoubleCosetEquiv v q ρ hρ hcomp Q₀ P hP
  let t (γ : Gal(Ω/K)) := E (DoubleCoset.mk ρ.ker ((Q₀.inertia Gal(Ω/K)).map q) (q γ))
  have hcenter (γ : Gal(Ω/K)) :
      (Place.fiberCenter L v (t γ).property).asIdeal =
        absoluteNormalizationPrimeContraction
          (A := v.toValuationSubring) (L := L) (Omega := Ω) (γ • Q₀) :=
    normalizationPlaceDoubleCosetEquiv_mk_fiberCenter v q ρ hρ hcomp Q₀ P hP γ
  have ht : t σ = t τ := by
    apply Subtype.ext
    exact Place.eq_of_fiberCenter_eq (t σ).property (t τ).property
      (HeightOneSpectrum.ext ((hcenter σ).trans (heq.trans (hcenter τ).symm)))
  have hcoset := E.injective ht
  rw [hρker, hI] at hcoset
  exact hcoset

private theorem conjugate_coordinate_images
    {P R Γ H G A : Type*} [Group H] [Group G] [Group A]
    (i : H →* G) (ab : H →* A) (q : Γ → G) (I : P → Subgroup G)
    (J : P → Γ → Subgroup H) (C : R → Subgroup A) (z : P → Γ → R)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hz : ∀ r, ∃ p σ, z p σ = r)
    (hJ : ∀ p σ, (J p σ).map i = (I p).map (MulAut.conj (q σ)).toMonoidHom ⊓ i.range)
    (hC : ∀ p σ, (J p σ).map ab = C (z p σ)) :
    (∀ p σ, ab '' {h | i h ∈ (I p).map (MulAut.conj (q σ)).toMonoidHom} =
      (C (z p σ) : Set A)) ∧
    ab '' {h | i h ∈ conjugacySaturation (⋃ p, (I p : Set G))} = ⋃ r, (C r : Set A) := by
  have coord (p : P) (σ : Γ) :
      ab '' {h | i h ∈ (I p).map (MulAut.conj (q σ)).toMonoidHom} =
        (C (z p σ) : Set A) := by
    let T := (I p).map (MulAut.conj (q σ)).toMonoidHom
    have hpre : T.comap i = J p σ := by
      apply Subgroup.map_injective hi
      rw [Subgroup.map_comap_eq, hJ, inf_comm]
    change ((T.comap i).map ab : Set A) = _
    rw [hpre, hC]
  refine ⟨coord, ?_⟩
  ext a
  constructor
  · rintro ⟨h, ⟨g, t, ht, hgt⟩, rfl⟩
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp ht
    obtain ⟨σ, rfl⟩ := hq g
    apply Set.mem_iUnion.mpr
    refine ⟨z p σ, ?_⟩
    rw [← coord p σ]
    exact ⟨h, ⟨t, hp, hgt⟩, rfl⟩
  · intro ha
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp ha
    obtain ⟨p, σ, rfl⟩ := hz r
    rw [← coord p σ] at hr
    obtain ⟨h, ⟨t, ht, hti⟩, rfl⟩ := hr
    exact ⟨h, ⟨q σ, t, Set.mem_iUnion.mpr ⟨p, ht⟩, hti⟩, rfl⟩

section

variable
    {κ : Type} [Field κ] [CharZero κ] [IsAlgClosed κ]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
    [IsLocallyNoetherian U] [ConnectedSpace U] [CompactSpace U]
    [Algebra κ U.functionField] [IsCurveOver κ U.functionField]
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    [Algebra κ Ω] [IsScalarTower κ U.functionField Ω]
    (M : CurveModel κ U.functionField)
    (jU : U ⟶ M.C) [IsOpenImmersion jU]
    [QuasiCompact jU] [QuasiSeparated jU]
    (hjU : DenseRange jU)
    (hbase : algebraMap U.functionField U.functionField =
      (jU.denseFieldMap hjU).comp M.ffEquiv.toRingHom)
    (Qfamily : ∀ p : M.openBoundaryPlaces jU,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [hQfamily : ∀ p, (Qfamily p).IsMaximal]
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W)

include hbase in
/-- The abelian cusp coordinates of a connected cover match the actual
contraction of each translated normalization prime.
The compactification and its field identification come from the original
cover, and the cover is not assumed Galois. -/
theorem connectedCover_abelianized_cuspCoordinates_with_base :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L :=
      finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable K L :=
      isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := IsScalarTower.of_algHom j
    let : IsSepClosure L Ω :=
      ⟨IsSepClosure.sep_closed K,
        Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let jL := W.left.fromSpecStalk (genericPoint W.left)
    let hpoint : (ξ L Ω ≫ jL) ≫ W.hom = U.genericExtensionMorphism Ω :=
      finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
    let H := π₁ᵉᵗ(ξ L Ω ≫ jL)
    let i := (pointedFundamentalGroupHom W.hom (ξ L Ω ≫ jL)
      (U.genericExtensionMorphism Ω) hpoint).toMonoidHom
    let : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
    let : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower κ L Ω := by
      apply IsScalarTower.of_algebraMap_eq'
      ext a
      change algebraMap κ Ω a = j (algebraMap K L (algebraMap κ K a))
      exact (IsScalarTower.algebraMap_apply κ K Ω a).trans
        (j.commutes (algebraMap κ K a)).symm
    let : IsFiniteEtale (show W.left ⟶ U from W.hom) := W.prop
    let : CompactSpace W.left :=
      QuasiCompact.compactSpace_of_compactSpace (show W.left ⟶ U from W.hom)
    ∃ (Mc : CurveModel κ L) (jW : W.left ⟶ Mc.C) (hopen : IsOpenImmersion jW),
      letI : IsOpenImmersion jW := hopen
      ∃ (hjW : DenseRange jW)
        (hcover : algebraMap L L = (jW.denseFieldMap hjW).comp Mc.ffEquiv.toRingHom),
      (jW ≫ Mc.toBase = W.hom ≫ jU ≫ M.toBase) ∧
      ∀ (Qc : ∀ r : Mc.openBoundaryPlaces jW,
          Ideal (normalizationCommAlgCat r.val.toValuationSubring Ω))
        (hQc : ∀ r, (Qc r).IsMaximal),
        let : ∀ r, (Qc r).IsMaximal := hQc
        let q := absoluteGenericGaloisToFundamentalGroup U Ω
        ∃ z : M.openBoundaryPlaces jU → Gal(Ω/K) → Mc.openBoundaryPlaces jW,
          (∀ (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)),
            ∃ P : HeightOneSpectrum (Place.integralClosureAt L p.val),
              P.asIdeal = absoluteNormalizationPrimeContraction
                (A := p.val.toValuationSubring) (L := L) (Omega := Ω)
                (σ • (show Ideal (integralClosure p.val.toValuationSubring Ω) from Qfamily p)) ∧
              (z p σ).val = Place.placeOfPrime P) ∧
          (∀ (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)), (z p σ).val.restrict K = p.val) ∧
          (∀ (_ : IsGalois W) (p : M.openBoundaryPlaces jU) (σ τ : Gal(Ω/K)),
            z p σ = z p τ →
            let H := MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w
            let I := genericPlaceInertia U p.val (Qfamily p)
            DoubleCoset.mk H I (q σ) = DoubleCoset.mk H I (q τ)) ∧
          (∀ (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)), (TopologicalAbelianization.mk H) ''
            {h : H | i h ∈ (genericPlaceInertia U p.val (Qfamily p)).map
              (MulAut.conj (q σ)).toMonoidHom} =
            ((boundaryPlaceInertiaHom Mc jW hjW hcover Qc (z p σ)).toMonoidHom.range :
              Set (TopologicalAbelianization H))) ∧
          (TopologicalAbelianization.mk H) ''
            {h : H | i h ∈ conjugacySaturation
              (⋃ p : M.openBoundaryPlaces jU,
                SetLike.coe (genericPlaceInertia U p.val (Qfamily p)))} =
            ⋃ r : Mc.openBoundaryPlaces jW,
              ((boundaryPlaceInertiaHom Mc jW hjW hcover Qc r).toMonoidHom.range :
                Set (TopologicalAbelianization H)) := by
  intro integral K L baseAlgebra finiteExtension separableExtension g j
    ambientAlgebra ambientTower sepClosure jL hpoint H i coefficientAlgebra
    coefficientTower constantAmbientTower finiteEtale compact
  classical
  let G := π₁ᵉᵗ(U.genericExtensionMorphism Ω)
  have hcompact := exists_open_cover_curveModel_square_boundary_with_functionField_of_perfectField M
    jU W
  have hcAlg := finiteEtaleFunctionField_constantAlgebra_eq M jU hjU hbase W
  dsimp only at hcompact hcAlg
  rw [← hcAlg] at hcompact
  obtain ⟨Mc, d, jW, hd, hfinite, hopen, hsquare, hboundary, hcover⟩ := hcompact
  let : IsFinite d := hfinite
  let : IsOpenImmersion jW := hopen
  have hjW : DenseRange jW :=
    jW.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace jW
  have hcoverLiteral := hcover hjW
  have hWsurj : Function.Surjective W.hom := fun x =>
    W.hom.isClosedMap.isClosed_range.closure_eq.le (finiteEtale_hom_denseRange_of_isConnected W x)
  have hdsurj : Function.Surjective d :=
    surjective_finite_extension_of_open_square jU W.hom hWsurj jW d hsquare
  have hfield : (M.finiteCurveFieldMap Mc d hd hdsurj).toRingHom = algebraMap K L :=
    finiteCurveFieldMap_eq_of_literal_open_square M Mc d hd hdsurj
      jU jW W.hom hjU hjW (finiteEtale_hom_denseRange_of_isConnected W)
      hsquare hbase hcoverLiteral
  have hstruct : jW ≫ Mc.toBase = W.hom ≫ jU ≫ M.toBase := by
    rw [← hd, ← Category.assoc, hsquare, Category.assoc]
  refine ⟨Mc, jW, hopen, hjW, hcoverLiteral, hstruct, ?_⟩
  intro Qc hQc boundaryMaximal qU
  let : ∀ p : M.openBoundaryPlaces jU,
      (show Ideal (integralClosure p.val.toValuationSubring Ω) from Qfamily p).IsMaximal :=
    hQfamily
  let I (p : M.openBoundaryPlaces jU) : Subgroup G :=
    genericPlaceInertia U p.val (Qfamily p)
  let ab := TopologicalAbelianization.mk H
  let C (r : Mc.openBoundaryPlaces jW) : Subgroup (TopologicalAbelianization H) :=
    (boundaryPlaceInertiaHom Mc jW hjW hcoverLiteral Qc r).toMonoidHom.range
  have hi : Function.Injective i :=
    pointedFundamentalGroupHom_injective W (ξ L Ω ≫ jL)
      (U.genericExtensionMorphism Ω) hpoint
  let Q0 (p : M.openBoundaryPlaces jU) :
      Ideal (integralClosure p.val.toValuationSubring Ω) := Qfamily p
  let (p : M.openBoundaryPlaces jU) : (Q0 p).IsMaximal := hQfamily p
  let Qσ (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) :
      Ideal (integralClosure p.val.toValuationSubring Ω) :=
    σ • Q0 p
  let (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) : (Qσ p σ).IsMaximal := by
    change (σ • Q0 p).IsMaximal
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective _
      (MulSemiringAction.toRingAut Gal(Ω/K)
        (integralClosure p.val.toValuationSubring Ω) σ).symm.surjective
  choose P hP using fun (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) =>
    exists_heightOneSpectrum_absoluteNormalizationPrimeContraction
      (L := L) p.val (Qσ p σ)
  let φ := M.finiteCurveFieldMap Mc d hd hdsurj
  have hrestrict (r : Place κ L) :
      r.restrictAlong φ (M.finiteCurveFieldMap_integral Mc d hd hdsurj) = r.restrict K := by
    apply Place.ext
    ext a
    exact iff_of_eq (congrArg (· ∈ r.toValuationSubring) (DFunLike.congr_fun hfield a))
  have hboundaryPlace (r : Place κ L) :
      r ∈ Mc.openBoundaryPlaces jW ↔
        r.restrict K ∈ M.openBoundaryPlaces jU := by
    rw [M.openBoundaryPlaces_eq_restrict_preimage Mc d hd hdsurj jU jW hboundary]
    change r.restrictAlong φ _ ∈ M.openBoundaryPlaces jU ↔ _
    rw [hrestrict r]
  let z (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) :
      Mc.openBoundaryPlaces jW :=
    ⟨Place.placeOfPrime (P p σ), (hboundaryPlace _).mpr (by
      rw [Place.restrict_placeOfPrime]
      exact p.property)⟩
  have hzsurj (r : Mc.openBoundaryPlaces jW) :
      ∃ (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)), z p σ = r := by
    let p : M.openBoundaryPlaces jU :=
      ⟨r.val.restrict K, (hboundaryPlace r.val).mp r.property⟩
    let Pr := Place.fiberCenter L p.val (show r.val.restrict K = p.val from rfl)
    obtain ⟨σ, hσ⟩ :=
      exists_smul_absoluteNormalizationPrimeContraction_eq p.val Pr (Qfamily p)
    have hPr : P p σ = Pr := HeightOneSpectrum.ext ((hP p σ).trans hσ)
    refine ⟨p, σ, Subtype.ext ?_⟩
    change Place.placeOfPrime (P p σ) = r.val
    rw [hPr]
    exact Place.eq_of_fiberCenter_eq (Place.restrict_placeOfPrime Pr)
      (show r.val.restrict K = p.val from rfl) (Place.fiberCenter_placeOfPrime Pr)
  let R (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) :=
    (Place.placeOfPrime (P p σ)).toValuationSubring
  let QB (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) :=
    (Qσ p σ).comap (normalizationIntegralBaseRingEquiv
      p.val.toValuationSubring (Place.integralClosureAt L p.val) Ω).toRingHom
  let qloc (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) :=
    (QB p σ).map (normalizationBaseLocalizationRingMap
      (Place.integralClosureAt L p.val) (R p σ) Ω)
  let J (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) : Subgroup H :=
    genericPlaceInertia W.left (Place.placeOfPrime (P p σ)) (qloc p σ)
  have hactual (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) :
      (qloc p σ).IsMaximal ∧
        (J p σ).map i = genericPlaceInertia U p.val (Qσ p σ) ⊓ i.range :=
    connectedCover_actualPlaceInertia_image Ω p.val (Qσ p σ) W w
      (P p σ) (hP p σ)
  have hconj (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) :
      genericPlaceInertia U p.val (Qσ p σ) =
        (I p).map (MulAut.conj (qU σ)).toMonoidHom := by
    dsimp only [I]
    rw [genericPlaceInertia_eq_absoluteInertiaImage U p.val (Qσ p σ),
      genericPlaceInertia_eq_absoluteInertiaImage U p.val (Qfamily p)]
    exact inertia_smul_map (Q0 p) σ qU
  have hJ (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) :
      (J p σ).map i =
        (I p).map (MulAut.conj (qU σ)).toMonoidHom ⊓ i.range := by
    rw [← hconj p σ]
    exact (hactual p σ).2
  have hC (p : M.openBoundaryPlaces jU) (σ : Gal(Ω/K)) :
      (J p σ).map ab = C (z p σ) := by
    let : (show Ideal (normalizationCommAlgCat (z p σ).val.toValuationSubring Ω)
      from qloc p σ).IsMaximal := (hactual p σ).1
    exact boundaryInertia_abelianized_range_eq_coordinate_of_maximal
      Mc jW hjW hcoverLiteral Qc (z p σ) (qloc p σ)
  refine ⟨z, (fun p σ => ⟨P p σ, hP p σ, rfl⟩), ?_, ?_,
    conjugate_coordinate_images i ab qU I J C z hi
      (absoluteGenericGaloisToFundamentalGroup_surjective U Ω) hzsurj hJ hC⟩
  · intro p σ
    exact Place.restrict_placeOfPrime (P p σ)
  · intro hW p σ τ he
    let : _root_.IsGalois K L := isGalois_functionField_of_isGalois_finiteEtale W hW
    apply connectedCover_cuspDoubleCoset_eq_of_primeContraction p.val (Qfamily p) W hW w
    have hprime : P p σ = P p τ :=
      (Place.fiberEquiv L p.val).symm.injective
        (Subtype.ext (congrArg (fun r : Mc.openBoundaryPlaces jW => r.val) he))
    exact (hP p σ).symm.trans ((congrArg HeightOneSpectrum.asIdeal hprime).trans (hP p τ))

end

/-- The abelian images of all cuspidal elements lying in the prescribed
connected cover are exactly the boundary coordinate ranges of that cover.
The compactification and its field identification come from the original
cover, and the cover is not assumed Galois. -/
theorem connectedCover_abelianized_cuspSaturation_eq_boundaryRanges_with_base
    {κ : Type} [Field κ] [CharZero κ] [IsAlgClosed κ]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
    [IsLocallyNoetherian U] [ConnectedSpace U] [CompactSpace U]
    [Algebra κ U.functionField] [IsCurveOver κ U.functionField]
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    [Algebra κ Ω] [IsScalarTower κ U.functionField Ω]
    (M : CurveModel κ U.functionField)
    (jU : U ⟶ M.C) [IsOpenImmersion jU]
    [QuasiCompact jU] [QuasiSeparated jU]
    (hjU : DenseRange jU)
    (hbase : algebraMap U.functionField U.functionField =
      (jU.denseFieldMap hjU).comp M.ffEquiv.toRingHom)
    (Qfamily : ∀ p : M.openBoundaryPlaces jU,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [hQfamily : ∀ p, (Qfamily p).IsMaximal]
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L :=
      finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable K L :=
      isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := IsScalarTower.of_algHom j
    let : IsSepClosure L Ω :=
      ⟨IsSepClosure.sep_closed K,
        Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let jL := W.left.fromSpecStalk (genericPoint W.left)
    let hpoint : (ξ L Ω ≫ jL) ≫ W.hom = U.genericExtensionMorphism Ω :=
      finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
    let H := π₁ᵉᵗ(ξ L Ω ≫ jL)
    let i := (pointedFundamentalGroupHom W.hom (ξ L Ω ≫ jL)
      (U.genericExtensionMorphism Ω) hpoint).toMonoidHom
    let : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
    let : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower κ L Ω := by
      apply IsScalarTower.of_algebraMap_eq'
      ext a
      change algebraMap κ Ω a = j (algebraMap K L (algebraMap κ K a))
      exact (IsScalarTower.algebraMap_apply κ K Ω a).trans
        (j.commutes (algebraMap κ K a)).symm
    let : IsFiniteEtale (show W.left ⟶ U from W.hom) := W.prop
    let : CompactSpace W.left :=
      QuasiCompact.compactSpace_of_compactSpace (show W.left ⟶ U from W.hom)
    ∃ (Mc : CurveModel κ L) (jW : W.left ⟶ Mc.C) (hopen : IsOpenImmersion jW),
      letI : IsOpenImmersion jW := hopen
      ∃ (hjW : DenseRange jW)
        (hcover : algebraMap L L = (jW.denseFieldMap hjW).comp Mc.ffEquiv.toRingHom),
      (jW ≫ Mc.toBase = W.hom ≫ jU ≫ M.toBase) ∧
      ∀ (Qc : ∀ r : Mc.openBoundaryPlaces jW,
          Ideal (normalizationCommAlgCat r.val.toValuationSubring Ω))
        (hQc : ∀ r, (Qc r).IsMaximal),
        let : ∀ r, (Qc r).IsMaximal := hQc
        (TopologicalAbelianization.mk H) ''
          {h : H | i h ∈ conjugacySaturation
            (⋃ p : M.openBoundaryPlaces jU,
              (genericPlaceInertia U p.val (Qfamily p) :
                Set (Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap U.functionField Ω)) ≫
                  U.fromSpecStalk (genericPoint U))))))} =
          ⋃ r : Mc.openBoundaryPlaces jW,
            ((boundaryPlaceInertiaHom Mc jW hjW hcover Qc r).toMonoidHom.range :
              Set (TopologicalAbelianization H)) := by
  intro integral K L baseAlgebra finiteExtension separableExtension g j
    ambientAlgebra ambientTower sepClosure jL hpoint H i coefficientAlgebra
    coefficientTower constantAmbientTower finiteEtale compact
  obtain ⟨Mc, jW, hopen, hjW, hcover, hbaseW, h⟩ :=
    connectedCover_abelianized_cuspCoordinates_with_base M jU hjU hbase Qfamily W w
  refine ⟨Mc, jW, hopen, hjW, hcover, hbaseW, ?_⟩
  intro Qc hQc _
  obtain ⟨_, _, _, _, _, hRanges⟩ := h Qc hQc
  exact hRanges

/-- The original export, retaining its existing interface. -/
theorem connectedCover_abelianized_cuspSaturation_eq_boundaryRanges
    {κ : Type} [Field κ] [CharZero κ] [IsAlgClosed κ]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
    [IsLocallyNoetherian U] [ConnectedSpace U] [CompactSpace U]
    [Algebra κ U.functionField] [IsCurveOver κ U.functionField]
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    [Algebra κ Ω] [IsScalarTower κ U.functionField Ω]
    (M : CurveModel κ U.functionField)
    (jU : U ⟶ M.C) [IsOpenImmersion jU]
    [QuasiCompact jU] [QuasiSeparated jU]
    (hjU : DenseRange jU)
    (hbase : algebraMap U.functionField U.functionField =
      (jU.denseFieldMap hjU).comp M.ffEquiv.toRingHom)
    (Qfamily : ∀ p : M.openBoundaryPlaces jU,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [hQfamily : ∀ p, (Qfamily p).IsMaximal]
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L :=
      finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable K L :=
      isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := IsScalarTower.of_algHom j
    let : IsSepClosure L Ω :=
      ⟨IsSepClosure.sep_closed K,
        Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let jL := W.left.fromSpecStalk (genericPoint W.left)
    let hpoint : (ξ L Ω ≫ jL) ≫ W.hom = U.genericExtensionMorphism Ω :=
      finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
    let H := π₁ᵉᵗ(ξ L Ω ≫ jL)
    let i := (pointedFundamentalGroupHom W.hom (ξ L Ω ≫ jL)
      (U.genericExtensionMorphism Ω) hpoint).toMonoidHom
    let : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
    let : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower κ L Ω := by
      apply IsScalarTower.of_algebraMap_eq'
      ext a
      change algebraMap κ Ω a = j (algebraMap K L (algebraMap κ K a))
      exact (IsScalarTower.algebraMap_apply κ K Ω a).trans
        (j.commutes (algebraMap κ K a)).symm
    let : IsFiniteEtale (show W.left ⟶ U from W.hom) := W.prop
    let : CompactSpace W.left :=
      QuasiCompact.compactSpace_of_compactSpace (show W.left ⟶ U from W.hom)
    ∃ (Mc : CurveModel κ L) (jW : W.left ⟶ Mc.C) (hopen : IsOpenImmersion jW),
      letI : IsOpenImmersion jW := hopen
      ∃ (hjW : DenseRange jW)
        (hcover : algebraMap L L = (jW.denseFieldMap hjW).comp Mc.ffEquiv.toRingHom),
      ∀ (Qc : ∀ r : Mc.openBoundaryPlaces jW,
          Ideal (normalizationCommAlgCat r.val.toValuationSubring Ω))
        (hQc : ∀ r, (Qc r).IsMaximal),
        let : ∀ r, (Qc r).IsMaximal := hQc
        (TopologicalAbelianization.mk H) ''
          {h : H | i h ∈ conjugacySaturation
            (⋃ p : M.openBoundaryPlaces jU,
              (genericPlaceInertia U p.val (Qfamily p) :
                Set (Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap U.functionField Ω)) ≫
                  U.fromSpecStalk (genericPoint U))))))} =
          ⋃ r : Mc.openBoundaryPlaces jW,
            ((boundaryPlaceInertiaHom Mc jW hjW hcover Qc r).toMonoidHom.range :
              Set (TopologicalAbelianization H)) := by
  intro integral K L baseAlgebra finiteExtension separableExtension g j
    ambientAlgebra ambientTower sepClosure jL hpoint H i coefficientAlgebra
    coefficientTower constantAmbientTower finiteEtale compact
  classical
  obtain ⟨Mc, jW, hopen, hjW, hcover, _hstruct, hRanges⟩ :=
    connectedCover_abelianized_cuspSaturation_eq_boundaryRanges_with_base
      M jU hjU hbase Qfamily W w
  exact ⟨Mc, jW, hopen, hjW, hcover, hRanges⟩

end EtaleFundamentalGroups.Inertia
