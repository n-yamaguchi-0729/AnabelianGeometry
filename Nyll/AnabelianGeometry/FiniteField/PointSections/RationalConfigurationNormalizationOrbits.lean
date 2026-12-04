/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.RationalConfigurationFirstCoverSeparation
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationDecompositionBaseLocalization
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.SchemeTheory.Normalization.OpenGenericExtension
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenMemFinsetField
public import Nyll.SchemeTheory.Affine.StalkLocalization
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect

/-!
# Original normalization orbits on a split rational model

An original affine normalization prime is localized at its actual base point.
The concrete stalk-to-place equivalence identifies the resulting local ring
with the native rational place. The localization preserves the full original
decomposition subgroup, so the local pair-function separation applies to the
original global first-cover points.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian SchemeTheory TopologicalSpace
open scoped Pointwise

namespace AnabelianGeometry.FiniteField

attribute [local instance] AlgebraicCurve.CurveModel.isIntegral
  AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.smooth
attribute [local instance]
  AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring

attribute [local instance] normalizationCommAlgGaloisAction

private theorem normalizationStabilizer_eq_ambientStabilizer
    (A F Ω : Type u) [CommRing A] [Field F] [Field Ω]
    [Algebra A F] [IsFractionRing A F] [Algebra F Ω] [Algebra A Ω]
    [IsScalarTower A F Ω] [Algebra.IsAlgebraic F Ω]
    (Q : Ideal (normalizationCommAlgCat A Ω)) :
    MulAction.stabilizer Gal(Ω/F) Q =
      MulAction.stabilizer Gal(Ω/F) (show Ideal (integralClosure A Ω) from Q) := by
  apply Subgroup.ext
  intro σ
  change (σ • Q = Q) ↔
    (σ • (show Ideal (integralClosure A Ω) from Q) = Q)
  have haction : (show Ideal (integralClosure A Ω) from σ • Q) =
      σ • (show Ideal (integralClosure A Ω) from Q) := by
    apply Ideal.ext
    intro b
    have hb : (show integralClosure A Ω from
        σ⁻¹ • (show normalizationCommAlgCat A Ω from b)) = σ⁻¹ • b := by
      apply Subtype.ext
      exact (congrArg (fun f : normalizationCommAlgCat A Ω →+* Ω => f b)
        (normalizationCommAlg_action_comp_inclusion A F Ω σ⁻¹)).symm
    exact (Ideal.mem_pointwise_smul_iff_inv_smul_mem
      (a := σ) (S := Q) (x := (show normalizationCommAlgCat A Ω from b))).trans
        ((Iff.of_eq (congrArg (fun t : integralClosure A Ω => t ∈ Q) hb)).trans
          (Ideal.mem_pointwise_smul_iff_inv_smul_mem
            (a := σ) (S := (show Ideal (integralClosure A Ω) from Q)) (x := b)).symm)
  exact Iff.of_eq (congrArg (fun I : Ideal (integralClosure A Ω) => I = Q) haction)

/-- The original affine normalization prime supplies a native maximal prime
at the actual rational place with exactly the same full decomposition subgroup. -/
theorem rationalConfiguration_exists_nativePrime_of_chart
    (k Ω : Type u) [Field k] [Field Ω]
    {U : Scheme.{u}} [IsIntegral U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j]
    [Algebra U.functionField Ω] [IsGalois U.functionField Ω]
    (V : (projectiveLineRatFuncModel k).C.Opens) (hV : IsAffineOpen V) [Nonempty V]
    (x : Projectivization k (k × k)) (hx : projectiveRationalPoint x ∈ V) :
    let _ := rationalConfigurationFunctionFieldAlgebra k j
    let p := rationalConfigurationNativePlace k j x
    let _ := j.functionFieldAlgebraOfIsOpenImmersionAffine V
    let _ := j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
    let _ : Algebra (projectiveLineRatFuncModel k).C.functionField Ω :=
      ((algebraMap U.functionField Ω).comp
        j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
    let _ := (projectiveLineRatFuncModel k).C.affineExtensionAlgebra V Ω
    let _ := j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
    let _ : Algebra p.toValuationSubring Ω :=
      ((algebraMap U.functionField Ω).comp
        (algebraMap p.toValuationSubring U.functionField)).toAlgebra
    let _ : IsScalarTower p.toValuationSubring U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (normalizationCommAlgCat Γ((projectiveLineRatFuncModel k).C, V) Ω))
      [Q.IsPrime] [Q.LiesOver (hV.primeIdealOf ⟨projectiveRationalPoint x, hx⟩).asIdeal],
      ∃ q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω),
        q.IsMaximal ∧ MulAction.stabilizer Gal(Ω/U.functionField) Q =
          MulAction.stabilizer Gal(Ω/U.functionField) q := by
  intro kF p RF RFrac CΩ RΩ RFΩ pΩ pFΩ Q hQ hQP
  let M := projectiveLineRatFuncModel k
  let R := Γ(M.C, V)
  let A := M.C.presheaf.stalk (projectiveRationalPoint x)
  let P := (hV.primeIdealOf ⟨projectiveRationalPoint x, hx⟩).asIdeal
  let e := rationalConfigurationNativeStalkEquiv k j x
  let : Algebra R A := (M.C.presheaf.germ V (projectiveRationalPoint x) hx).hom.toAlgebra
  let : Algebra R p.toValuationSubring :=
    (e.toRingHom.comp (M.C.presheaf.germ V (projectiveRationalPoint x) hx).hom).toAlgebra
  let eR : A ≃ₐ[R] p.toValuationSubring := { e with commutes' := fun _ => rfl }
  have : IsLocalization.AtPrime A P := hV.isLocalization_stalk ⟨projectiveRationalPoint x, hx⟩
  have : IsLocalization.AtPrime p.toValuationSubring P :=
    (IsLocalization.isLocalization_iff_of_algEquiv P.primeCompl eR).mp inferInstance
  have : IsScalarTower R p.toValuationSubring U.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change j.functionFieldRingEquivOfIsOpenImmersion (M.C.germToFunctionField V a) =
      ((rationalConfigurationNativeStalkEquiv k j x
        (M.C.presheaf.germ V (projectiveRationalPoint x) hx a) : p.toValuationSubring) :
          U.functionField)
    rw [rationalConfigurationNativeStalkEquiv_coe,
      M.C.algebraMap_germ_eq_germToFunctionField hx a]
  have : IsScalarTower R p.toValuationSubring Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap R Ω a =
      algebraMap U.functionField Ω
        (algebraMap p.toValuationSubring U.functionField (algebraMap R p.toValuationSubring a))
    rw [← IsScalarTower.algebraMap_apply R p.toValuationSubring U.functionField,
      ← IsScalarTower.algebraMap_apply R U.functionField Ω]
  let q := Q.map (normalizationBaseLocalizationRingMap R p.toValuationSubring Ω)
  have hlocal := normalizationDecomposition_eq_of_primeLocalization
    R p.toValuationSubring U.functionField Ω P Q
  exact ⟨q, hlocal.1, hlocal.2.trans
    (normalizationStabilizer_eq_ambientStabilizer p.toValuationSubring U.functionField Ω q).symm⟩

/-- On the actual split model, equal original first-cover stabilizers at
rational base points give an original Galois displacement with trivial
arithmetic label. The chart primes and all local decomposition comparisons
are constructed, including when either point lies on the boundary. -/
theorem rationalConfiguration_exists_geometric_normalization_displacement
    (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [CompactSpace U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (s : Finset (Projectivization k (k × k))) (hs : 2 < s.card)
    (homit : ∀ a ∈ s, projectiveRationalPoint a ∉ Set.range j)
    (hcard : 1 < Nat.card kˣ) (x y : Projectivization k (k × k))
    (z z' : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hx : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z = projectiveRationalPoint x)
    (hy : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z' = projectiveRationalPoint y)
    (hD :
      let π := arithmeticFundamentalGroupHom k κ (j ≫ (projectiveLineRatFuncModel k).toBase)
        (U.genericExtensionMorphism Ω)
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z) =
        MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z')) :
    let _ := openGenericNormalizationPointAction j Ω
    ∃ σ : Gal(Ω/U.functionField),
      arithmeticFundamentalGroupHom k κ (j ≫ (projectiveLineRatFuncModel k).toBase)
          (U.genericExtensionMorphism Ω) (absoluteGenericGaloisToFundamentalGroup U Ω σ) = 1 ∧
        σ • z = z' := by
  classical
  let : Fintype k := Fintype.ofFinite k
  intro action
  let M := projectiveLineRatFuncModel k
  let F := U.functionField
  let : Algebra k F := rationalConfigurationFunctionFieldAlgebra k j
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω := IsSepClosed.lift (K := k) (L := κ) (M := Ω)
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq fun a => (α.commutes a).symm
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of k), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun t => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase t).2)
  let π := arithmeticFundamentalGroupHom k κ (j ≫ M.toBase) (U.genericExtensionMorphism Ω)
  let qFirst := (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom.comp
    (fieldSourceAbsoluteGaloisHom F Ω (U.fromSpecStalk (genericPoint U))).toMonoidHom
  let p := rationalConfigurationNativePlace k j x
  let p' := rationalConfigurationNativePlace k j y
  let : Algebra p.toValuationSubring Ω :=
    ((algebraMap F Ω).comp (algebraMap p.toValuationSubring F)).toAlgebra
  have : IsScalarTower p.toValuationSubring F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k p.toValuationSubring Ω :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap F Ω (algebraMap k F a) =
        algebraMap F Ω (algebraMap p.toValuationSubring F (algebraMap k p.toValuationSubring a))
      rw [← IsScalarTower.algebraMap_apply k p.toValuationSubring F]
  let : Algebra p'.toValuationSubring Ω :=
    ((algebraMap F Ω).comp (algebraMap p'.toValuationSubring F)).toAlgebra
  have : IsScalarTower p'.toValuationSubring F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k p'.toValuationSubring Ω :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap F Ω (algebraMap k F a) =
        algebraMap F Ω (algebraMap p'.toValuationSubring F (algebraMap k p'.toValuationSubring a))
      rw [← IsScalarTower.algebraMap_apply k p'.toValuationSubring F]
  let P := (U.genericExtensionMorphism Ω ≫ j).fromNormalization
  obtain ⟨V, hV, hmem⟩ := AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset_of_field
    M.toBase ({P z, P z'} : Finset M.C)
  have hzV : P z ∈ V := hmem _ (Finset.mem_insert_self _ _)
  have hz'V : P z' ∈ V := hmem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hxV : projectiveRationalPoint x ∈ V := hx ▸ hzV
  have hyV : projectiveRationalPoint y ∈ V := hy ▸ hz'V
  let : Nonempty V := ⟨⟨P z, hzV⟩⟩
  let R := Γ(M.C, V)
  let : Algebra R F := j.functionFieldAlgebraOfIsOpenImmersionAffine V
  have : IsFractionRing R F := j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
  let : Algebra M.C.functionField Ω :=
    ((algebraMap F Ω).comp j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
  let : Algebra R Ω := M.C.affineExtensionAlgebra V Ω
  have : IsScalarTower R F Ω := j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
  obtain ⟨Q, hQ, hQbase⟩ := exists_openGenericNormalizationChart_point j Ω V hV z hzV
  obtain ⟨Q', hQ', hQ'base⟩ := exists_openGenericNormalizationChart_point j Ω V hV z' hz'V
  have hQunder : Q.asIdeal.under R = (hV.primeIdealOf ⟨projectiveRationalPoint x, hxV⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal
      (hQbase.trans (congrArg hV.primeIdealOf (Subtype.ext hx)))
  have hQ'under : Q'.asIdeal.under R = (hV.primeIdealOf ⟨projectiveRationalPoint y, hyV⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal
      (hQ'base.trans (congrArg hV.primeIdealOf (Subtype.ext hy)))
  have : Q.asIdeal.LiesOver (hV.primeIdealOf ⟨projectiveRationalPoint x, hxV⟩).asIdeal :=
    ⟨hQunder.symm⟩
  have : Q'.asIdeal.LiesOver (hV.primeIdealOf ⟨projectiveRationalPoint y, hyV⟩).asIdeal :=
    ⟨hQ'under.symm⟩
  have hnative := rationalConfiguration_exists_nativePrime_of_chart k Ω j V hV x hxV
  have hnative' := rationalConfiguration_exists_nativePrime_of_chart k Ω j V hV y hyV
  obtain ⟨q, hq, hDq⟩ := @hnative Q.asIdeal Q.isPrime ⟨hQunder.symm⟩
  obtain ⟨q', hq', hDq'⟩ := @hnative' Q'.asIdeal Q'.isPrime ⟨hQ'under.symm⟩
  have : q.IsMaximal := hq
  have : q'.IsMaximal := hq'
  let D (t : (U.genericExtensionMorphism Ω ≫ j).normalization) :=
    MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π t)
  have hDQ := (firstCoverNormalizationPoint_stabilizer_chart j Ω π V hV Q).symm.trans
    (((congrArg D hQ).trans (hD.trans (congrArg D hQ').symm)).trans
      (firstCoverNormalizationPoint_stabilizer_chart j Ω π V hV Q'))
  have hDlocal : (qFirst.comp
      (normalizationDecompositionInclusion p.toValuationSubring F Ω q)).range =
      (qFirst.comp (normalizationDecompositionInclusion p'.toValuationSubring F Ω q')).range := by
    ext g
    constructor
    · rintro ⟨d, rfl⟩
      have hd : d.val ∈ MulAction.stabilizer Gal(Ω/F)
          (show Ideal (normalizationCommAlgCat R Ω) from Q.asIdeal) :=
        (congrArg (fun H : Subgroup Gal(Ω/F) => d.val ∈ H) hDq).mpr d.property
      have hm : qFirst d.val ∈
          (qFirst.comp (normalizationDecompositionInclusion R F Ω Q'.asIdeal)).range :=
        hDQ ▸ (show qFirst d.val ∈ (qFirst.comp
          (normalizationDecompositionInclusion R F Ω Q.asIdeal)).range from ⟨⟨d.val, hd⟩, rfl⟩)
      obtain ⟨e, he⟩ := hm
      exact ⟨⟨e.val, (congrArg (fun H : Subgroup Gal(Ω/F) => e.val ∈ H) hDq').mp
        e.property⟩, he⟩
    · rintro ⟨d, rfl⟩
      have hd : d.val ∈ MulAction.stabilizer Gal(Ω/F)
          (show Ideal (normalizationCommAlgCat R Ω) from Q'.asIdeal) :=
        (congrArg (fun H : Subgroup Gal(Ω/F) => d.val ∈ H) hDq').mpr d.property
      have hm : qFirst d.val ∈
          (qFirst.comp (normalizationDecompositionInclusion R F Ω Q.asIdeal)).range :=
        hDQ.symm ▸ (show qFirst d.val ∈ (qFirst.comp
          (normalizationDecompositionInclusion R F Ω Q'.asIdeal)).range from ⟨⟨d.val, hd⟩, rfl⟩)
      obtain ⟨e, he⟩ := hm
      exact ⟨⟨e.val, (congrArg (fun H : Subgroup Gal(Ω/F) => e.val ∈ H) hDq).mp
        e.property⟩, he⟩
  have hxy : x = y := rationalConfiguration_eq_of_firstDecompositionImage_eq
    k κ Ω j s hs homit hcard x y q q' hDlocal
  have hbase : P z = P z' := hx.trans ((congrArg projectiveRationalPoint hxy).trans hy.symm)
  obtain ⟨σ, hσ⟩ := exists_openGenericNormalizationPoint_smul_eq j Ω z z' hbase
  obtain ⟨d, hd⟩ := exists_normalLocalDecomposition_lift_constants
    k p.toValuationSubring F κ Ω q
    (rationalPlaceResidueMap p (rationalConfigurationNativePlace_isRational k j x))
    (rationalPlaceResidueMap_ker p (rationalConfigurationNativePlace_isRational k j x))
    ((σ.restrictScalars k).restrictNormal κ)
  have hdz : d.val ∈ MulAction.stabilizer Gal(Ω/F) z := by
    have hdQ : d.val ∈ MulAction.stabilizer Gal(Ω/F)
        (show Ideal (normalizationCommAlgCat R Ω) from Q.asIdeal) :=
      (congrArg (fun H : Subgroup Gal(Ω/F) => d.val ∈ H) hDq).mpr d.property
    have hchart : d.val ∈ MulAction.stabilizer Gal(Ω/F)
        (openGenericNormalizationChart j Ω V hV Q) :=
      (congrArg (fun H : Subgroup Gal(Ω/F) => d.val ∈ H)
        (openGenericNormalizationPointAction_stabilizer j Ω V hV Q)).mpr
          ⟨⟨d.val, hdQ⟩, rfl⟩
    exact (congrArg (fun t => d.val ∈ MulAction.stabilizer Gal(Ω/F) t) hQ).mp hchart
  let ρ : Gal(Ω/F) →* Gal(κ/k) :=
    (AlgEquiv.restrictNormalHom κ).comp (AlgEquiv.restrictScalarsHom k)
  have hlabel : ρ (σ * d.val⁻¹) = 1 := by
    rw [map_mul, map_inv, show ρ d.val = ρ σ from hd, mul_inv_cancel]
  have hΩbase : U.genericExtensionMorphism Ω ≫ (j ≫ M.toBase) = ξ k Ω := by
    change (ξ F Ω ≫ U.fromSpecStalk (genericPoint U)) ≫ (j ≫ M.toBase) = _
    rw [Category.assoc, rationalConfiguration_generic_comp_base k j, ← Spec.map_comp]
    rfl
  refine ⟨σ * d.val⁻¹, ?_, ?_⟩
  · have hrestriction := fieldSource_arithmetic_restriction_of_finite_base k F κ Ω
      (j ≫ M.toBase) (U.fromSpecStalk (genericPoint U)) hΩbase (σ * d.val⁻¹)
    have hgeneric := congrArg
      (fun q : Gal(Ω/F) →* π₁ᵉᵗ(U.genericExtensionMorphism Ω) => π (q (σ * d.val⁻¹)))
      (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω)
    exact hgeneric.trans (hrestriction.trans hlabel)
  · rw [mul_smul]
    exact (congrArg (fun t => σ • t)
      ((MulAction.stabilizer Gal(Ω/F) z).inv_mem hdz)).trans hσ

/-- Equality of stabilizers determines the actual geometric first-cover orbit
on a split rational model, with the original open, field and normalization. -/
theorem rationalConfiguration_firstCoverGeometricOrbit_eq_of_stabilizer_eq
    (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [CompactSpace U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (s : Finset (Projectivization k (k × k))) (hs : 2 < s.card)
    (homit : ∀ a ∈ s, projectiveRationalPoint a ∉ Set.range j)
    (hcard : 1 < Nat.card kˣ) (x y : Projectivization k (k × k))
    (z z' : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hx : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z = projectiveRationalPoint x)
    (hy : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z' = projectiveRationalPoint y)
    (hD :
      let π := arithmeticFundamentalGroupHom k κ (j ≫ (projectiveLineRatFuncModel k).toBase)
        (U.genericExtensionMorphism Ω)
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z) =
        MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z')) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ (projectiveLineRatFuncModel k).toBase)
      (U.genericExtensionMorphism Ω)
    firstCoverGeometricNormalizationOrbit j Ω π (firstCoverNormalizationPointMk j Ω π z) =
      firstCoverGeometricNormalizationOrbit j Ω π (firstCoverNormalizationPointMk j Ω π z') := by
  intro π
  let _ := openGenericNormalizationPointAction j Ω
  obtain ⟨σ, hσ, hσz⟩ := rationalConfiguration_exists_geometric_normalization_displacement
    k κ Ω j s hs homit hcard x y z z' hx hy hD
  have hlabel : arithmeticFirstProjection π (firstNormalizationGaloisMap Ω π σ) = 1 := hσ
  apply (firstCoverGeometricNormalizationOrbit_eq_iff j Ω π _ _).mpr
  refine ⟨⟨firstNormalizationGaloisMap Ω π σ, hlabel⟩, ?_⟩
  exact (firstCoverNormalizationPointAction_mk j Ω π σ z).trans
    (congrArg (firstCoverNormalizationPointMk j Ω π) hσz)

end AnabelianGeometry.FiniteField
