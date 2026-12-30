/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CoverCuspOrbits
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSquareBoundary
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverConstantField
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSquareFunctionField

/-! # The geometric boundary of an actual finite étale cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve IsDedekindDomain SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open AnabelianGeometry.WeightFiltration
open AlgebraicCurves.Models.Proofs
open CurveModel_exists_algHom_finiteAlong_pointEquivPlace_restrictAlong_of_isFinite.AlgebraicCurve
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  placeBaseAmbientAlgebra placeBaseAmbientTower normalizationInertiaImageAction
  CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The finite-cover boundary is the sum of the actual double-coset fibres.
The marking keeps both the projection of a place to the base curve and
the normalization prime of every translated geometric lift. -/
theorem exists_connectedCoverCuspBoundaryEquiv
    {κ : Type} [Field κ] [CharZero κ] [IsAlgClosed κ]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    [ConnectedSpace U] [Algebra κ U.functionField] [IsCurveOver κ U.functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω]
    (M : CurveModel κ U.functionField)
    (j : U ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hj : DenseRange j)
    (hf : algebraMap U.functionField U.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    (Q : ∀ s : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
    [∀ s, (Q s).IsMaximal]
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable K L := isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let r := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := r.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun a => (r.commutes a).symm)
    let : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
    let : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq' rfl
    let G := π₁ᵉᵗ(U.genericExtensionMorphism Ω)
    let H := MulAction.stabilizer G w
    let I (s : M.openBoundaryPlaces j) : Subgroup G := genericPlaceInertia U s.val (Q s)
    let q := absoluteGenericGaloisToFundamentalGroup U Ω
    ∃ (N : CurveModel κ L) (d : N.C ⟶ M.C) (jW : W.left ⟶ N.C)
      (hopen : IsOpenImmersion jW),
      let : IsOpenImmersion jW := hopen
      d ≫ M.toBase = N.toBase ∧ IsFinite d ∧ jW ≫ d = W.hom ≫ j ∧
      (∀ v : Place κ L, (M.pointEquivPlace.symm (v.restrict K)).val =
        (N.pointEquivPlace.symm v).val ≫ d) ∧
      ∃ (τ : (Σ s : M.openBoundaryPlaces j, DoubleCoset.Quotient
        (H : Set G) (I s : Set G)) ≃ N.openBoundaryPlaces jW),
        (∀ z, (τ z).val.restrict K = z.1.val) ∧
        ∀ (s : M.openBoundaryPlaces j) (σ : Gal(Ω/K)),
          ∃ P : HeightOneSpectrum (Place.integralClosureAt L s.val),
            (τ ⟨s, DoubleCoset.mk H (I s) (q σ)⟩).val = Place.placeOfPrime P ∧
            P.asIdeal = absoluteNormalizationPrimeContraction
              (A := s.val.toValuationSubring) (L := L) (Omega := Ω)
              (σ • (show Ideal (integralClosure s.val.toValuationSubring Ω) from Q s)) := by
  intro hInt K L hKL hfin hsep g r hLΩ hKLΩ hκL hκKL G H I q
  classical
  have hmodels := exists_open_cover_curveModel_square_boundary_with_functionField_of_perfectField M
    j W
  have hcoeff := finiteEtaleFunctionField_constantAlgebra_eq M j hj hf W
  dsimp only at hmodels hcoeff
  rw [← hcoeff] at hmodels
  obtain ⟨N, d, jW, hd, hdFinite, hopen, hSquare, hBoundary, hfield⟩ := hmodels
  let : IsOpenImmersion jW := hopen
  let : IsFinite d := hdFinite
  have hDense : DenseRange jW :=
    jW.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace jW
  have hWsurj : Function.Surjective W.hom := by
    intro x
    have hx := (finiteEtale_hom_denseRange_of_isConnected W) x
    rw [W.hom.isClosedMap.isClosed_range.closure_eq] at hx
    exact hx
  have hdSurj : Function.Surjective d :=
    surjective_finite_extension_of_open_square j W.hom hWsurj jW d hSquare
  let f := M.finiteCurveFieldMap N d hd hdSurj
  have hf' : f.toRingHom = algebraMap K L :=
    finiteCurveFieldMap_eq_of_literal_open_square M N d hd hdSurj j jW W.hom
      hj hDense (finiteEtale_hom_denseRange_of_isConnected W) hSquare hf (hfield hDense)
  have hr (v : Place κ L) :
      v.restrictAlong f (M.finiteCurveFieldMap_integral N d hd hdSurj) = v.restrict K := by
    apply Place.ext
    ext a
    change f.toRingHom a ∈ v.toValuationSubring ↔ algebraMap K L a ∈ v.toValuationSubring
    rw [DFunLike.congr_fun hf' a]
  have hpoints (v : Place κ L) : (M.pointEquivPlace.symm (v.restrict K)).val =
      (N.pointEquivPlace.symm v).val ≫ d := by
    have h := FFLeg.point_compat κ M N d hd hdSurj v
    exact (congrArg (fun w => (M.pointEquivPlace.symm w).val) (hr v).symm).trans h
  have hmem (v : Place κ L) :
      v ∈ N.openBoundaryPlaces jW ↔ v.restrict K ∈ M.openBoundaryPlaces j := by
    rw [M.openBoundaryPlaces_eq_restrict_preimage N d hd hdSurj j jW hBoundary]
    change v.restrictAlong f _ ∈ M.openBoundaryPlaces j ↔ _
    rw [hr v]
  choose e he using fun (s : M.openBoundaryPlaces j) =>
    exists_connectedCoverCuspPrimeEquiv s.val (Q s) W w
  let Umap (z : Σ s : M.openBoundaryPlaces j, DoubleCoset.Quotient (H : Set G) (I s : Set G)) :
      N.openBoundaryPlaces jW :=
    ⟨Place.placeOfPrime (e z.1 z.2), (hmem _).mpr (by
      rw [Place.restrict_placeOfPrime]
      exact z.1.property)⟩
  have hres (z : Σ s : M.openBoundaryPlaces j,
      DoubleCoset.Quotient (H : Set G) (I s : Set G)) :
      (Umap z).val.restrict K = z.1.val := Place.restrict_placeOfPrime (e z.1 z.2)
  have hinj : Function.Injective Umap := by
    rintro ⟨s, a⟩ ⟨t, b⟩ hab
    have hst : s = t := Subtype.ext ((hres ⟨s, a⟩).symm.trans
      ((congrArg (fun v : N.openBoundaryPlaces jW => v.val.restrict K) hab).trans
        (hres ⟨t, b⟩)))
    subst t
    have hv : Place.placeOfPrime (e s a) = Place.placeOfPrime (e s b) :=
      congrArg (fun v : N.openBoundaryPlaces jW => v.val) hab
    have hw : (⟨_, Place.restrict_placeOfPrime (e s a)⟩ :
        {v : Place κ L // v.restrict K = s.val}) =
        ⟨_, Place.restrict_placeOfPrime (e s b)⟩ := Subtype.ext hv
    have hpr := congrArg (fun v : {v : Place κ L // v.restrict K = s.val} =>
      Place.fiberCenter L s.val v.property) hw
    rw [Place.fiberCenter_placeOfPrime, Place.fiberCenter_placeOfPrime] at hpr
    have h : a = b := (e s).injective hpr
    exact congrArg (Sigma.mk s) h
  have hsurj : Function.Surjective Umap := by
    intro v
    let s : M.openBoundaryPlaces j := ⟨v.val.restrict K, (hmem _).mp v.property⟩
    let hv : v.val.restrict K = s.val := rfl
    let P := Place.fiberCenter L s.val hv
    obtain ⟨a, ha⟩ := (e s).surjective P
    refine ⟨⟨s, a⟩, Subtype.ext ?_⟩
    change Place.placeOfPrime (e s a) = v.val
    rw [ha]
    exact Place.eq_of_fiberCenter_eq (Place.restrict_placeOfPrime P) hv
      (Place.fiberCenter_placeOfPrime P)
  refine ⟨N, d, jW, hopen, hd, hdFinite, hSquare, hpoints,
    Equiv.ofBijective Umap ⟨hinj, hsurj⟩, hres, ?_⟩
  intro s σ
  exact ⟨e s (DoubleCoset.mk H (I s) (q σ)), rfl, he s σ⟩

end EtaleFundamentalGroups.Inertia
