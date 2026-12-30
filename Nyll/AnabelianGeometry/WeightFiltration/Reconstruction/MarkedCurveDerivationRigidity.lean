/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.MarkedDerivationOrders
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusEqGenusFF
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosedTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalLSpaceZero
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SinglePointSectionOrder
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerToFunctionFieldEqSmulDCoord
public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusResidue
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveRingEquivFunctionField
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental
public import Nyll.AlgebraicCurves.Models.FunctionFields.RangeAlgebraMapFunctionFieldEqIInf
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.FinitePresentation
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleAffineChartBasis
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterGeometricTangent

/-!
# Derivations from infinitesimal marked affine isomorphisms

The second coordinate of an endomorphism lift to the dual numbers is a derivation.
The lift and its derivation extend from a domain to its function field.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve AlgebraicCurve.Modulus
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open scoped BigOperators nonZeroDivisors

universe u

namespace AnabelianGeometry.WeightFiltration

private theorem exists_exact_pole_order_of_large_degree
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (P : Place K F)
    (n : ℕ) (hn : 2 * genusFF K F ≤ n) :
    ∃ h : F, h ∈ LSpace (Finsupp.single P (n : ℤ)) ∧ h ≠ 0 ∧ P.ord h = -(n : ℤ) := by
  classical
  let D : Divisor K F := Finsupp.single P (n : ℤ)
  let D' : Divisor K F := D - Finsupp.single P 1
  have : Nonempty (Place K F) := ⟨P⟩
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := finiteDimensional_lSpace_zero K F
  have : FiniteDimensional K (LSpace D') := finiteDimensional_lSpace D'
  have hDegP : P.deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed P
  have hDeg : D.degree = n := by
    simp only [D, Divisor.degree_single, hDegP, Nat.cast_one, mul_one]
  have hDeg' : D'.degree = (n : ℤ) - 1 := by
    simp only [D', map_sub, hDeg, Divisor.degree_single, hDegP, Nat.cast_one, mul_one]
  have hLarge : 2 * (genusFF K F : ℤ) - 1 ≤ D'.degree := by
    rw [hDeg']
    omega
  have hLarger : 2 * (genusFF K F : ℤ) - 1 ≤ D.degree := by omega
  obtain ⟨x, hx, hfin, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have hDim := ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable 
    K x hx hfin hsep D hLarger
  have hDim' := ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable 
    K x hx hfin hsep D' hLarge
  have hNonle : ¬ LSpace D ≤ LSpace D' := by
    intro hle
    have h := Submodule.finrank_mono hle
    change ell D ≤ ell D' at h
    omega
  obtain ⟨f, hf, hf'⟩ : ∃ f, f ∈ LSpace D ∧ f ∉ LSpace D' := by
    by_contra h
    apply hNonle
    intro f hf
    by_contra hf'
    exact h ⟨f, hf, hf'⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf' (LSpace D').zero_mem
  refine ⟨f, hf, hf0, ?_⟩
  simpa only [D, Finsupp.single_eq_same] using ord_eq_neg_of_mem_lSpace_not_mem_sub_single P hf hf'

private theorem reducedMarkedDivisor_apply
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [DecidableEq (Place K F)] (marks : Finset (Place K F)) (v : Place K F) :
    (∑ w ∈ marks, Finsupp.single w (1 : ℤ) : Divisor K F) v =
      if v ∈ marks then 1 else 0 := by
  simp only [sum_apply, Finsupp.single_apply, Finset.sum_ite_eq]

private theorem place_order_of_localized_identityLift
    {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    let : Algebra K Γ(C, U) := algebraOfHom c U
    let : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    let : IsScalarTower K Γ(C, U) C.functionField := affineChart_functionField_scalarTower c U
    ∀ (f : Γ(C, U) →ₐ[K] DualNumber Γ(C, U))
      (_hf : (TrivSqZeroExt.fstHom K Γ(C, U) Γ(C, U)).comp f = AlgHom.id K Γ(C, U))
      (g : C.functionField →ₐ[K] DualNumber C.functionField)
      (_hField : ∀ z : Γ(C, U), g (algebraMap Γ(C, U) C.functionField z) =
        DualNumber.mapAlgHom (IsScalarTower.toAlgHom K Γ(C, U) C.functionField) (f z))
      (v : Place K C.functionField) (hx : pointOfPlace c v ∈ U),
      0 ≤ v.ord (g v.orderUniformizer).snd ∧
        ((∀ z, (C.evaluation U (pointOfPlace c v) hx) (f z).snd = 0) →
          (g v.orderUniformizer).snd ≠ 0 → 1 ≤ v.ord (g v.orderUniformizer).snd) := by
  intro sectionsAlg fieldAlg tower f hf g hField v hx
  let x := pointOfPlace c v
  let S := (↑(C.presheaf.stalk x) : Type u)
  let : Algebra Γ(C, U) S := C.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  let : Algebra K (C.presheaf.stalk x) := (stalkBase c x).toAlgebra
  have : IsScalarTower K Γ(C, U) (C.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (C.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) x hx
        (c.appTop ((Scheme.ΓSpecIso (.of K)).inv a))).symm
  have : IsScalarTower K (C.presheaf.stalk x) C.functionField :=
    IsScalarTower.of_algebraMap_eq (baseToFunctionField_apply_eq_algebraMap_stalk c x)
  have : IsScalarTower Γ(C, U) (C.presheaf.stalk x) C.functionField :=
    AlgebraicGeometry.functionField_isScalarTower C U (⟨x, hx⟩ : U)
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization p.primeCompl (C.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨localLift, hLocalRed, hLocal⟩ := DualNumber.exists_localization_identityLift
    (S := S) p.primeCompl f hf
  let e := stalkEquivAtPlace c v
  have he (z : S) : (e z : C.functionField) = algebraMap S C.functionField z := rfl
  have ht : v.ord v.orderUniformizer = 1 := v.ord_uniformizer
  have ht0 : v.orderUniformizer ≠ 0 := by
    intro h
    rw [h, v.ord_zero] at ht
    exact zero_ne_one ht
  let t : v.toValuationSubring := ⟨v.orderUniformizer, v.mem_of_ord_nonneg ht0 (by omega)⟩
  let localT := e.symm t
  have hT : algebraMap S C.functionField localT = v.orderUniformizer :=
    (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply t))
  have hCo := DualNumber.localization_identityLift_map_compatible 
    p.primeCompl f localLift g hLocal hField
    localT
  have hCo' : (g v.orderUniformizer).snd = (e (localLift localT).snd : C.functionField) := by
    rw [hT] at hCo
    exact hCo.trans (he _).symm
  refine ⟨?_, ?_⟩
  · rw [hCo']
    exact v.ord_nonneg_of_mem (e (localLift localT).snd).property
  · intro hMark hNonzero
    let : Algebra K (IsLocalRing.ResidueField S) :=
      ((IsLocalRing.residue S).comp (algebraMap K S)).toAlgebra
    let q : S →ₐ[K] IsLocalRing.ResidueField S :=
      { toRingHom := IsLocalRing.residue S, commutes' := fun _ => rfl }
    have hEval (z : Γ(C, U)) : q (algebraMap Γ(C, U) S (f z).snd) = 0 := hMark z
    have hResidue := DualNumber.snd_localization_lift_vanishes_of_snd_vanishes p.primeCompl
      f localLift hLocalRed hLocal q hEval localT
    have hStalk : (localLift localT).snd ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalRing.residue_eq_zero_iff _).mp hResidue
    have hValuation : e (localLift localT).snd ∈
        IsLocalRing.maximalIdeal v.toValuationSubring := by
      rw [← IsLocalRing.map_ringEquiv_maximalIdeal e]
      exact Ideal.mem_map_of_mem e.toRingHom hStalk
    have hOut : (e (localLift localT).snd : C.functionField) ≠ 0 := hCo' ▸ hNonzero
    rw [hCo']
    have hOrd :=
      (v.mem_maximalIdeal_iff_ord_pos hOut (e (localLift localT).snd).property).mp hValuation
    omega

private def identityLift_of_derivation
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] (δ : Derivation K A A) :
    A →ₐ[K] DualNumber A where
  toFun z := (z, δ z)
  map_one' := TrivSqZeroExt.ext rfl δ.map_one_eq_zero
  map_zero' := TrivSqZeroExt.ext rfl (map_zero δ)
  map_add' a b := TrivSqZeroExt.ext rfl (map_add δ a b)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (show (a * b : A) = a * b from rfl) ?_
    change δ (a * b) = a * δ b + δ a * b
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b (δ a)]
  commutes' k := by
    rw [TrivSqZeroExt.algebraMap_eq_inl']
    exact TrivSqZeroExt.ext rfl (δ.map_algebraMap k)

/-- On the affine complement of one marked point of a smooth proper curve,
a derivation preserving the complete high bounded-pole space and vanishing on
the remaining marked evaluations vanishes. The stalks, residue maps and
function-field algebra are the ones of the given scheme. -/
theorem derivation_eq_zero_of_affine_markedCurve_boundedPoleBasis
    {K I : Type u} [Field K] [IsAlgClosed K] [CharZero K] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    let : Algebra K Γ(C, U) := algebraOfHom c U
    let : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    let : IsScalarTower K Γ(C, U) C.functionField := affineChart_functionField_scalarTower c U
    ∀ (P : Place K C.functionField) (marks : Finset (Place K C.functionField)),
      P ∈ marks → (U : Set C) = {pointOfPlace c P}ᶜ →
      ∀ (n : ℕ), 0 < n → 2 * genusFF K C.functionField ≤ n →
      0 < Divisor.degree (∑ v ∈ marks, Finsupp.single v (1 : ℤ)) +
        2 * (genusFF K C.functionField : ℤ) - 2 →
      ∀ (a : I → Γ(C, U)),
        Submodule.map ((Algebra.linearMap Γ(C, U) (↑C.functionField : Type u)).restrictScalars K)
          (Submodule.span K (Set.range a)) = LSpace (Finsupp.single P (n : ℤ)) →
        ∀ δ : Derivation K Γ(C, U) Γ(C, U),
          (∀ i, δ (a i) ∈ Submodule.span K (Set.range a)) →
          (∀ (v : Place K C.functionField), v ∈ marks →
            ∀ (hv : pointOfPlace c v ∈ U) z,
              (C.evaluation U (pointOfPlace c v) hv) (δ z) = 0) →
          δ = 0 := by
  classical
  intro sectionAlgebra fieldAlgebra sectionTower P marks hP hComp n hn hnLarge hStable a ha δ
    hBound hMark
  have : IsCurveOver K C.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one c (RingEquiv.refl _) (fun _ => rfl)
  have : Algebra.EssFiniteType K C.functionField := essFiniteType_functionField c
  have : HasCanonicalDivisor (K := K) (F := C.functionField) := hasCanonicalDivisor_of_isCurveOver
  have : ∀ v : Place K C.functionField, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : IsFractionRing Γ(C, U) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C U hU
  obtain ⟨x, hx, hFinite, _⟩ := IsCurveOver.exists_separating_transcendental
    (K := K) (F := C.functionField)
  have : FiniteDimensional (IntermediateField.adjoin K ({x} : Set C.functionField))
      C.functionField :=
    hFinite
  have hRR : FunctionFieldRiemannRoch K C.functionField :=
    functionFieldRiemannRoch_of_isAlgClosed_of_transcendental hx hFinite
  have hConst : ConstantsAreBase K C.functionField :=
    constantsAreBase_of_isAlgClosed_of_transcendental x hx
  have hDuality : WeilDualityAdelic K C.functionField :=
    weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists hRR
      (stichtenothGenusExists_of_isCurveOver hConst)
  have hGenus := genus_eq_genusFF hRR hDuality hConst
  let f := identityLift_of_derivation δ
  have hf : (TrivSqZeroExt.fstHom K Γ(C, U) Γ(C, U)).comp f = AlgHom.id K Γ(C, U) :=
    AlgHom.ext fun _ => rfl
  obtain ⟨g, hg, hField⟩ := DualNumber.exists_localization_identityLift (S := C.functionField)
    (nonZeroDivisors Γ(C, U)) f hf
  let δF := DualNumber.derivationOfIdentityLift g hg
  have hDer (z : Γ(C, U)) : δF (algebraMap Γ(C, U) C.functionField z) =
      algebraMap Γ(C, U) C.functionField (δ z) := congrArg TrivSqZeroExt.snd (hField z)
  let V := Submodule.span K (Set.range a)
  have hV : V ≤ V.comap δ.toLinearMap := Submodule.span_le.mpr (fun _ ⟨i, hi⟩ =>
    hi ▸ hBound i)
  obtain ⟨f₀, hf₀, hf₀nz, hf₀ord⟩ := exists_exact_pole_order_of_large_degree P n hnLarge
  let toFunctionField :=
    (Algebra.linearMap Γ(C, U) (↑C.functionField : Type u)).restrictScalars K
  have hInChart : f₀ ∈ Submodule.map toFunctionField V := ha.symm ▸ hf₀
  obtain ⟨z, hz, hzF⟩ := Submodule.mem_map.mp hInChart
  have hImage : δF f₀ ∈ LSpace (Finsupp.single P (n : ℤ)) := by
    rw [← ha]
    refine Submodule.mem_map.mpr ⟨δ z, hV hz, ?_⟩
    change algebraMap Γ(C, U) C.functionField z = f₀ at hzF
    change algebraMap Γ(C, U) C.functionField (δ z) = δF f₀
    rw [← hzF, hDer]
  have hPoleBound : δF f₀ = 0 ∨ P.ord f₀ ≤ P.ord (δF f₀) := by
    rcases mem_lSpace_iff_ord.mp hImage with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa only [hf₀ord, Finsupp.single_eq_same] using h P)
  have hPoleCast : ((P.ord f₀ : ℤ) : K) ≠ 0 := by
    rw [hf₀ord]
    exact_mod_cast (show -(n : ℤ) ≠ 0 by omega)
  have hRational : P.IsRational :=
    P.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed P)
  have hAtP := P.derivation_uniformizer_vanishes_of_preserved_order x hRational
    (P.ord_uniformizer) hf₀nz hPoleCast δF hPoleBound
  let E : Divisor K C.functionField := ∑ w ∈ marks, Finsupp.single w (1 : ℤ)
  have hStable' : 0 < E.degree + 2 * (genus K C.functionField : ℤ) - 2 := by
    rw [hGenus]
    exact hStable
  have hZero : δF = 0 := by
    apply derivation_eq_zero_of_marked_uniformizer_orders hRR hConst E hStable' δF
    intro v hv₀
    change (∑ w ∈ marks, Finsupp.single w (1 : ℤ) : Divisor K C.functionField) v ≤
      v.ord (δF v.orderUniformizer)
    rw [reducedMarkedDivisor_apply]
    by_cases hvP : v = P
    · subst v
      rw [ite_eq_left hP]
      exact hAtP.resolve_left hv₀
    have hvU : pointOfPlace c v ∈ U := by
      change pointOfPlace c v ∈ (U : Set C)
      rw [hComp]
      exact fun he => hvP ((pointOfPlace_injective c) he)
    obtain ⟨hRegular, hVanishing⟩ :=
      place_order_of_localized_identityLift c U hU f hf g hField v hvU
    by_cases hv : v ∈ marks
    · rw [ite_eq_left hv]
      exact hVanishing (hMark v hv hvU) hv₀
    · rw [ite_eq_right hv]
      exact hRegular
  apply Derivation.ext
  intro z
  apply IsFractionRing.injective Γ(C, U) C.functionField
  have h := hDer z
  rw [hZero] at h
  simpa only [map_zero, zero_apply] using h.symm

private theorem range_sections_puncturedCurve
    {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    let : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    ∀ P : Place K C.functionField, (U : Set C) = {pointOfPlace c P}ᶜ →
      (algebraMap Γ(C, U) C.functionField).range =
        ⨅ (v : Place K C.functionField) (_ : v ≠ P), v.toValuationSubring.toSubring := by
  intro fieldAlgebra P hComp
  rw [range_algebraMap_functionField_eq_iInf_of_isAffineOpen c U hU]
  have htest (v : Place K C.functionField) :
      (∃ x : C, x ∈ U ∧ IsClosed ({x} : Set C) ∧
        (algebraMap (C.presheaf.stalk x) C.functionField).range =
          v.toValuationSubring.toSubring) ↔
        v ≠ P := by
    constructor
    · rintro ⟨x, hx, hClosed, hRange⟩ hv
      rw [hv] at hRange
      have hxP : x = pointOfPlace c P := (existsUnique_closedPoint_of_place c P).unique
        ⟨hClosed, hRange⟩ ⟨pointOfPlace_closed c P, pointOfPlace_range_stalk c P⟩
      change x ∈ (U : Set C) at hx
      rw [hComp, hxP] at hx
      exact hx rfl
    · intro hv
      refine ⟨pointOfPlace c v, ?_, pointOfPlace_closed c v, pointOfPlace_range_stalk c v⟩
      change pointOfPlace c v ∈ (U : Set C)
      rw [hComp]
      exact fun h => hv ((pointOfPlace_injective c) h)
  simp only [htest]

/-- A complete single-pole Riemann space has a finite basis of actual
sections on the affine complement of its marked point. -/
theorem exists_singlePoleBasis_affine_complement
    {K : Type u} [Field K] [PerfectField K] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    let _ : Algebra K Γ(C, U) := algebraOfHom c U
    let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    let _ : IsScalarTower K Γ(C, U) C.functionField := affineChart_functionField_scalarTower c U
    ∀ (P : Place K C.functionField), (U : Set C) = {pointOfPlace c P}ᶜ →
      ∀ n : ℕ, ∃ (m : ℕ) (a : Fin m → Γ(C, U)), LinearIndependent K a ∧
        Submodule.map ((Algebra.linearMap Γ(C, U) (↑C.functionField : Type u)).restrictScalars K)
          (Submodule.span K (Set.range a)) = LSpace (Finsupp.single P (n : ℤ)) := by
  classical
  intro hA hF hTower P hComp n
  have : IsCurveOver K C.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one c (RingEquiv.refl _) (fun _ => rfl)
  have : Algebra.EssFiniteType K C.functionField := essFiniteType_functionField c
  have : Nonempty (Place K C.functionField) := ⟨P⟩
  have : FiniteDimensional K (LSpace (0 : Divisor K C.functionField)) :=
    finiteDimensional_lSpace_zero K C.functionField
  let S := LSpace (Finsupp.single P (n : ℤ))
  have : FiniteDimensional K S := finiteDimensional_lSpace _
  let b := Module.finBasis K S
  let j := (Algebra.linearMap Γ(C, U) (↑C.functionField : Type u)).restrictScalars K
  have hpreimage (v : S) : ∃ x : Γ(C, U), j x = v.val := by
    change v.val ∈ (algebraMap Γ(C, U) C.functionField).range
    rw [range_sections_puncturedCurve c U hU P hComp]
    apply Subring.mem_iInf.mpr
    intro q
    apply Subring.mem_iInf.mpr
    intro hq
    rcases eq_or_ne v.val 0 with h0 | h0
    · rw [h0]
      exact q.toValuationSubring.toSubring.zero_mem
    · apply q.mem_of_ord_nonneg h0
      have hv := (mem_lSpace_iff_ord.mp v.property).resolve_left h0
      simpa only [Finsupp.single_eq_of_ne hq, neg_zero] using hv q
  choose a ha using fun i => hpreimage (b i)
  have hj : j ∘ a = S.subtype ∘ b := funext ha
  refine ⟨_, a, ?_, ?_⟩
  · apply LinearIndependent.of_comp j
    rw [hj]
    exact b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  · change Submodule.map j (Submodule.span K (Set.range a)) = S
    rw [Submodule.map_span, ← Set.range_comp, hj, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- The equations for a rational mark in the affine chart can use ordinary
scalar-valued algebra homomorphisms. They are the actual scheme evaluations. -/
theorem exists_algHom_affine_markEvaluation
    {K : Type u} [Field K] [IsAlgClosed K] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) [LocallyOfFiniteType c]
    (U : C.Opens) (x : C) (hx : x ∈ U) (hClosed : IsClosed ({x} : Set C)) :
    let : Algebra K Γ(C, U) := algebraOfHom c U
    ∃ p : Γ(C, U) →ₐ[K] K, ∀ z, residueBase c x (p z) = (C.evaluation U x hx) z := by
  intro sectionsAlgebra
  let : Algebra K (C.residueField x) := (residueBase c x).toAlgebra
  let : Algebra Γ(C, U) (C.presheaf.stalk x) := C.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  let : Algebra K (C.presheaf.stalk x) := (stalkBase c x).toAlgebra
  have : IsScalarTower K Γ(C, U) (C.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (C.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) x hx
        (c.appTop ((Scheme.ΓSpecIso (.of K)).inv a))).symm
  have : Module.Finite K (C.residueField x) :=
    RingHom.finite_algebraMap.mp (residueBase_finite c x hClosed)
  have : Algebra.IsIntegral K (C.residueField x) := Algebra.IsIntegral.of_finite _ _
  let e : K ≃ₐ[K] C.residueField x := AlgEquiv.ofBijective (Algebra.ofId K (C.residueField x))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := C.residueField x))
  let q : Γ(C, U) →ₐ[K] C.residueField x := {
    toRingHom := (C.evaluation U x hx).hom
    commutes' := fun k => by
      change IsLocalRing.residue (C.presheaf.stalk x)
        (algebraMap Γ(C, U) (C.presheaf.stalk x) (algebraMap K Γ(C, U) k)) = residueBase c x k
      rw [← IsScalarTower.algebraMap_apply K Γ(C, U) (C.presheaf.stalk x), residueBase_apply]
      rfl }
  refine ⟨e.symm.toAlgHom.comp q, ?_⟩
  intro z
  exact e.apply_symm_apply (q z)

/-- Every family spanning a sufficiently high complete bounded-pole space
generates the actual affine chart algebra and gives it a finite presentation.
The family can be the literal pullback of the chosen basis on the model. -/
theorem exists_boundedPolePresentation_affine_complement
    {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    let : Algebra K Γ(C, U) := algebraOfHom c U
    let : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    let : IsScalarTower K Γ(C, U) C.functionField := affineChart_functionField_scalarTower c U
    ∀ P : Place K C.functionField, (U : Set C) = {pointOfPlace c P}ᶜ →
      ∃ (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n →
        ∀ (I : Type u) [Fintype I] (a : I → Γ(C, U)),
          Submodule.map
            ((Algebra.linearMap Γ(C, U) (↑C.functionField : Type u)).restrictScalars K)
            (Submodule.span K (Set.range a)) = LSpace (Finsupp.single P (n : ℤ)) →
          ∃ relations : Finset (MvPolynomial I K),
            Function.Surjective (MvPolynomial.aeval a : MvPolynomial I K →ₐ[K] Γ(C, U)) ∧
            RingHom.ker (MvPolynomial.aeval a : MvPolynomial I K →ₐ[K] Γ(C, U)).toRingHom =
              Ideal.span (↑relations : Set (MvPolynomial I K)) := by
  classical
  intro sectionsAlgebra fieldAlgebra sectionTower P hComp
  let A := Γ(C, U)
  let j : A →+* C.functionField := algebraMap A C.functionField
  let eK := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have : Algebra.FiniteType K A :=
    (c.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective _ eK.symm.surjective)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := A)
  let need (z : A) := (-(P.ord (j z))).toNat
  let n₀ := ∑ z ∈ s, need z
  refine ⟨n₀, fun n hn I _ a hSpan => ?_⟩
  have hAtGen (z : A) (hz : z ∈ s) : j z ∈ LSpace (Finsupp.single P (n : ℤ)) := by
    rcases eq_or_ne (j z) 0 with h0 | h0
    · rw [h0]
      exact (LSpace _).zero_mem
    apply mem_lSpace_iff_ord.mpr
    right
    intro v
    by_cases hv : v = P
    · subst v
      rw [Finsupp.single_eq_same]
      have hNeed : need z ≤ n₀ := Finset.single_le_sum (fun k _ => Nat.zero_le (need k)) hz
      have hNeed' : (-(P.ord (j z))).toNat ≤ n := hNeed.trans hn
      omega
    · rw [Finsupp.single_eq_of_ne hv, neg_zero]
      have hRange : j z ∈ j.range := ⟨z, rfl⟩
      rw [show j.range = ⨅ w : Place K C.functionField,
        ⨅ _ : w ≠ P, w.toValuationSubring.toSubring from
        range_sections_puncturedCurve c U hU P hComp] at hRange
      exact v.ord_nonneg_of_mem ((Subring.mem_iInf.mp (Subring.mem_iInf.mp hRange v)) hv)
  have hzSpan (z : A) (hz : z ∈ s) : z ∈ Submodule.span K (Set.range a) := by
    have hMem := hAtGen z hz
    rw [← hSpan] at hMem
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hMem
    have hwz : w = z := C.germToFunctionField_injective U he
    exact hwz ▸ hw
  have hspanAdjoin :
      Submodule.span K (Set.range a) ≤ (Algebra.adjoin K (Set.range a)).toSubmodule :=
    Submodule.span_le.mpr (fun _ hz => Algebra.subset_adjoin hz)
  let e : MvPolynomial I K →ₐ[K] A := MvPolynomial.aeval a
  have hSurj : Function.Surjective e := by
    apply (AlgHom.range_eq_top e).mp
    change (MvPolynomial.aeval a).range = ⊤
    rw [← Algebra.adjoin_range_eq_range_aeval]
    apply top_unique
    rw [← hs]
    exact Algebra.adjoin_le (fun z hz => hspanAdjoin (hzSpan z hz))
  obtain ⟨relations, hRelations⟩ := IsNoetherian.noetherian (RingHom.ker e.toRingHom)
  exact ⟨relations, hSurj, hRelations.symm⟩

end AnabelianGeometry.WeightFiltration
