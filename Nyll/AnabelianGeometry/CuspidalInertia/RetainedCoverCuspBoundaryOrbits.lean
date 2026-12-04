/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CoverCuspBoundaryEquivalence
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspOrbitNaturality
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPlaceConjugatePrime

/-! # Realization of retained geometric cusp orbits on the actual finite cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve IsDedekindDomain SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open AnabelianGeometry.WeightFiltration AnabelianGeometry.CuspidalInertia
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] Place.instIsFractionRingIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  placeBaseAmbientAlgebra placeBaseAmbientTower normalizationInertiaImageAction
  CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Orbits of the retained geometric covering subgroup give the original
cover boundary whenever the marked geometric lift stabilizers are the
retained images of the actual cusp inertia groups. The equivalence
keeps the original finite normalization prime for each representative. -/
theorem exists_retainedCoverCuspBoundaryOrbitEquiv
    {κ : Type} [Field κ] [CharZero κ] [IsAlgClosed κ]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    [ConnectedSpace U] [Algebra κ U.functionField] [IsCurveOver κ U.functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω]
    (M : CurveModel κ U.functionField)
    (j : U ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hj : DenseRange j)
    (hf : algebraMap U.functionField U.functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (Q : ∀ s : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
    [∀ s, (Q s).IsMaximal]
    {G T : Type*} [Group G] [MulAction G T]
    (m : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →* G) (hm : Function.Surjective m)
    (H : Subgroup G) (t : M.openBoundaryPlaces j → T)
    (ht : Function.Bijective fun s => Quotient.mk (MulAction.orbitRel G T) (t s))
    (hI : ∀ s : M.openBoundaryPlaces j,
      Subgroup.map m (genericPlaceInertia U s.val (Q s)) = MulAction.stabilizer G (t s))
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W)
    (hw : MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w = H.comap m) :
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
    let Δ := π₁ᵉᵗ(U.genericExtensionMorphism Ω)
    let q := absoluteGenericGaloisToFundamentalGroup U Ω
    ∃ (N : CurveModel κ L) (d : N.C ⟶ M.C) (jW : W.left ⟶ N.C)
      (hopen : IsOpenImmersion jW),
      let : IsOpenImmersion jW := hopen
      d ≫ M.toBase = N.toBase ∧ IsFinite d ∧ jW ≫ d = W.hom ≫ j ∧
      (∀ v : Place κ L, (M.pointEquivPlace.symm (v.restrict K)).val =
        (N.pointEquivPlace.symm v).val ≫ d) ∧
      ∃ τ : MulAction.orbitRel.Quotient H T ≃ N.openBoundaryPlaces jW,
        (∀ (s : M.openBoundaryPlaces j) (g : Δ),
          (τ (Quotient.mk (MulAction.orbitRel H T) (m g • t s))).val.restrict K = s.val) ∧
        ∀ (s : M.openBoundaryPlaces j) (σ : Gal(Ω/K)),
          ∃ P : HeightOneSpectrum (Place.integralClosureAt L s.val),
            (τ (Quotient.mk (MulAction.orbitRel H T) (m (q σ) • t s))).val = Place.placeOfPrime P ∧
            P.asIdeal = absoluteNormalizationPrimeContraction
              (A := s.val.toValuationSubring) (L := L) (Omega := Ω)
              (σ • (show Ideal (integralClosure s.val.toValuationSubring Ω) from Q s)) := by
  intro hInt K L hKL hfin hsep g r hLΩ hKLΩ hκL hκKL Δ q
  obtain ⟨N, d, jW, hopen, hd, hfinite, hsquare, hpoints, ψ, hproj, hprime⟩ :=
    exists_connectedCoverCuspBoundaryEquiv M j hj hf Q W w
  let H₀ := MulAction.stabilizer Δ w
  let I₀ (s : M.openBoundaryPlaces j) : Subgroup Δ := genericPlaceInertia U s.val (Q s)
  let I (s : M.openBoundaryPlaces j) := MulAction.stabilizer G (t s)
  let F (s : M.openBoundaryPlaces j) :
      DoubleCoset.Quotient (H₀ : Set Δ) (I₀ s : Set Δ) ≃
        DoubleCoset.Quotient (H : Set G) (I s : Set G) :=
    (Quotient.congrRight (fun x y => by
      change DoubleCoset.setoid (H₀ : Set Δ) (I₀ s : Set Δ) x y ↔
        DoubleCoset.setoid (H.comap m : Set Δ) (I₀ s : Set Δ) x y
      rw [show H₀ = H.comap m from hw])).trans
      ((retainedCoverDoubleCosetEquiv m hm H (I₀ s)).trans
        (Quotient.congrRight (fun x y => by
          rw [show (I₀ s).map m = I s from hI s])))
  let f := (Equiv.sigmaCongrRight F).trans (cuspCoverOrbitSigmaEquiv t ht H)
  let B := f.symm.trans ψ
  have hrep (s : M.openBoundaryPlaces j) (x : Δ) :
      B (Quotient.mk (MulAction.orbitRel H T) (m x • t s)) =
        ψ ⟨s, DoubleCoset.mk H₀ (I₀ s) x⟩ := by
    have he : f ⟨s, DoubleCoset.mk H₀ (I₀ s) x⟩ =
        Quotient.mk (MulAction.orbitRel H T) (m x • t s) :=
      cuspCoverOrbitSigmaEquiv_mk t ht H s (m x)
    rw [← he]
    change ψ (f.symm (f ⟨s, DoubleCoset.mk H₀ (I₀ s) x⟩)) = _
    rw [f.symm_apply_apply]
  refine ⟨N, d, jW, hopen, hd, hfinite, hsquare, hpoints, B, ?_, ?_⟩
  · intro s x
    rw [hrep]
    exact hproj _
  · intro s σ
    rw [hrep]
    exact hprime s σ

/-- The normalization marking reads the actual geometric deck action by
restricting the same absolute representative to the covering field. -/
theorem placeOfPrime_absoluteContraction_deck
    {κ K L Ω : Type} [Field κ] [IsAlgClosed κ] [Field K] [Field L] [Field Ω]
    [Algebra κ K] [Algebra κ L] [Algebra K L] [IsScalarTower κ K L]
    [IsCurveOver κ K] [FiniteDimensional K L] [IsGalois K L]
    [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsSepClosure K Ω]
    (v : Place κ K) [Algebra v.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring K Ω] [IsScalarTower v.toValuationSubring L Ω]
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) (σ : Gal(Ω/K))
    (P P' : HeightOneSpectrum (Place.integralClosureAt L v))
    (hP : P.asIdeal = absoluteNormalizationPrimeContraction
      (A := v.toValuationSubring) (L := L) (Omega := Ω) Q)
    (hP' : P'.asIdeal = absoluteNormalizationPrimeContraction
      (A := v.toValuationSubring) (L := L) (Omega := Ω) (σ • Q)) :
    Place.placeOfPrime P' =
      AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L σ • Place.placeOfPrime P := by
  let a := AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L σ
  let h := (Place.restrict_ofAlgAut_smul a (Place.placeOfPrime P)).trans
    (Place.restrict_placeOfPrime P)
  have ht := Place.fiberCenter_ofAlgAut_smul_asIdeal v
    (Place.placeOfPrime P) (Place.restrict_placeOfPrime P) a
  apply Place.eq_of_fiberCenter_eq (Place.restrict_placeOfPrime P') h
  apply HeightOneSpectrum.ext
  rw [Place.fiberCenter_placeOfPrime, ht,
    Place.fiberCenter_placeOfPrime, hP', hP]
  exact absoluteNormalizationPrimeContraction_smul Q σ

end EtaleFundamentalGroups.Inertia
