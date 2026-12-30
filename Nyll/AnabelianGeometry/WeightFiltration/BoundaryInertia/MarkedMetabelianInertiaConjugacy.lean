module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalConfigurationCuspRecognition
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveCuspConjugacy
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurveInertiaMetabelianNormalizer
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianConjugationLifts
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedMetabelianCuspData
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence
public import Nyll.AnabelianGeometry.CuspidalInertia.PrimitiveInertiaImageComparison

/-!
# Metabelian inertia conjugacy for split genus-zero configurations

The original cusp action and a same-label geometric conjugator let the
free-basis conjugacy theorem lift equality of abelian inertia images. The
resulting conjugation carries the full closed inertia subgroup.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups.Inertia SchemeTheory
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.Completion ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

open scoped RatFunc

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace
  compactMarkedCuspKernel markedCuspSourceSMulRatFunc markedCuspSourceCurve

local instance markedInertiaConjugacyMetabelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (MaxSolvQuot G 2) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _
    (topDerivedTop_isClosedInst (G := G) (m := 2))

section SplitCusp

variable (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]

/-- Original split cusp data at a fixed ambient-field point. Both the scalar
action for every Galois label and the conjugacy criterion use the original
arithmetic quotient. -/
theorem rationalConfiguration_metabelian_cusp_data
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (ell : ℕ) [Fact ell.Prime] :
    let U := originalFieldGeometricScheme k κ s
    let X : Scheme := rationalConfigurationOpen s
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    let xi := U.genericExtensionMorphism Ω
    let q := arithmeticFundamentalGroupHom k κ f
      (rationalConfigurationArithmeticBasePoint k κ s Ω)
    let G := rationalConfigurationGeometricGroup k κ s Ω
    let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
    let m := proPMetabelianMk ell G
    let hM := proPMetabelian_hasPGroupOpenNormalBasis ell G
    let J := (rationalConfigurationChosenInertia k κ s Ω v).map m.toMonoidHom
    IsClosed (J : Set (MaxSolvQuot P 2)) ∧
      (∀ a ∈ J, ∀ b ∈ J, Commute a b) ∧
      Subgroup.normalizer (J : Set (MaxSolvQuot P 2)) = J ∧
      (∀ σ : Gal(κ/k), ∃ γ : ArithmeticProPMetabelianQuotient ell q,
        arithmeticProPMetabelianProjection ell q γ = σ ∧
          ∀ z ∈ J, geometricProPMetabelianConjugation k κ X f xi ell γ z =
            padicPowerHom ell hM z (Multiplicative.ofAdd
              (cyclotomicCharacter κ ell σ.toRingEquiv : ℤ_[ell]))) ∧
      ∃ x : MaxSolvQuot P 2, (Subgroup.zpowers x).topologicalClosure = J ∧
        ∃ (σ : Gal(κ/k)) (γ : ArithmeticProPMetabelianQuotient ell q),
          arithmeticProPMetabelianProjection ell q γ = σ ∧
          ∀ z : MaxSolvQuot P 2,
            metabelianAbelianProjection P z = metabelianAbelianProjection P x →
              (∃ h : MaxSolvQuot P 2,
                h * geometricProPMetabelianConjugation k κ X f xi ell γ z * h⁻¹ =
                  padicPowerHom ell hM z (Multiplicative.ofAdd
                    (cyclotomicCharacter κ ell σ.toRingEquiv : ℤ_[ell]))) →
              ∃ d : MaxSolvQuot P 2, d * z * d⁻¹ = x := by
  intro U X f xi q G P m hM J
  let i : X ⟶ projectiveLineScheme k := (rationalConfigurationOpen s).ι
  let M := projectiveLineRatFuncModel κ
  let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let : IsIntegral (projectiveLineScheme k) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  let : SmoothOfRelativeDimension 1 (π k 1) := projectiveLine_smoothOfRelativeDimension k
  let : GeometricallyIntegral (π k 1) := projectiveSpace_geometricallyIntegral k 1
  let : IsSepClosure k κ := inferInstance
  let : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
  let : QuasiCompact j := inferInstanceAs
    (QuasiCompact (rationalConfigurationBaseChangeChart k κ s))
  let : QuasiSeparated j := inferInstanceAs
    (QuasiSeparated (rationalConfigurationBaseChangeChart k κ s))
  let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
  let : IsSepClosure U.functionField Ω := inferInstance
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
  let : Algebra k Ω := rationalConfigurationBaseAmbientAlgebra k κ s Ω
  obtain ⟨hF, hκF, hκU, hkF, hkκ, hkkF⟩ := rationalConfigurationAmbient_scalarTowers k κ s Ω
  let : IsScalarTower (RatFunc κ) U.functionField Ω := hF
  let : IsScalarTower κ (RatFunc κ) Ω := hκF
  let : IsScalarTower κ U.functionField Ω := hκU
  let : IsScalarTower (RatFunc k) (RatFunc κ) Ω := hkF
  let : IsScalarTower k κ Ω := hkκ
  let : IsScalarTower k (RatFunc k) Ω := hkkF
  let : IsAlgClosure (RatFunc κ) Ω := rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
  let : IsAlgClosure (RatFunc k) Ω := rationalConfigurationAmbient_isAlgClosure_arithmetic k κ s Ω
  let : IsSepClosure (RatFunc κ) Ω := inferInstance
  let : IsSepClosure (RatFunc k) Ω := inferInstance
  let : IsGalois (RatFunc k) Ω := inferInstance
  let : Finite (M.openBoundaryPlaces j) := rationalConfigurationBoundaryPlaces_finite k κ s
  let : Nontrivial (M.openBoundaryPlaces j) :=
    rationalConfigurationBoundaryPlaces_nontrivial k κ s hs
  let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
  let : ∀ p, (Q p).IsMaximal := fun p => inferInstance
  obtain ⟨V, hV, hord⟩ := rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s v
  have hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hfield : algebraMap (RatFunc κ) U.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  have hthree := rationalConfigurationBoundaryPlaces_card_ge_three k κ s hs
  let I := rationalConfigurationChosenInertia k κ s Ω v
  let b : (primeToRootsSystem κ κ).inverseLimit →ₜ* G :=
    boundaryPlaceInertiaLift M j hj hfield Q v
  let ψ := m.comp b
  have hb : b.toMonoidHom.range = I := boundaryPlaceInertiaLift_range M j hj hfield Q v
  have hJ : ψ.toMonoidHom.range = J :=
    (MonoidHom.range_comp m.toMonoidHom b.toMonoidHom).trans
      (congrArg (fun U : Subgroup G => U.map m.toMonoidHom) hb)
  let gπ : G →ₜ* P := ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup ell) G)
  have hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) gπ.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  have hJ' : J = (I.map gπ.toMonoidHom).map (toMaxSolvQuot P 2) :=
    (Subgroup.map_map I (toMaxSolvQuot P 2) gπ.toMonoidHom).symm
  obtain ⟨w, hw⟩ := exists_ne v
  have hnorm := curve_metabelian_boundaryInertia_self_normalizing M j hj hfield
    v w hw.symm (Q v) ell P gπ hπ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hJ]
    exact ψ.continuous_toFun.isClosedMap.isClosed_range
  · intro a ha b' hb'
    obtain ⟨r, rfl⟩ := hJ.ge ha
    obtain ⟨t, rfl⟩ := hJ.ge hb'
    apply (commute_iff_eq _ _).mpr
    rw [← map_mul, ← map_mul]
    exact congrArg ψ (mul_comm r t)
  · rwa [hJ']
  · intro σ
    obtain ⟨γ, hγ, hact⟩ :=
      actual_rationalCusp_geometricMetabelian_cyclotomic
        (k := k) (κ := κ) (c := π k 1) (i := i)
        (M := M) (eC := projectiveLineBaseChangeIso k κ)
        (heC := projectiveLineBaseChangeIso_hom_snd k κ)
        (j := j) (hj := hj)
        (hproj := rationalConfigurationBaseChangeChart_comp_comparison_fst k κ s)
        (hbase := rationalConfigurationBaseChangeChart_comp_π k κ s)
        (hfield := hfield) (Q := Q) (V := V) (hV := hV)
        (projectiveLineBaseChangeProjection_denseRange k κ)
        (projectiveLineRatFuncEquiv k) (projectiveLineRatFuncModel_baseChange_hchart k κ)
        v hord (rationalConfigurationGeometricGenericPoint k κ s)
        (rationalConfigurationArithmeticGenericPoint k s)
        (rationalConfigurationGenericPoint_hchartpoint_of_hfield k κ s hfield)
        (rationalConfigurationGenericPoint_hpoint k κ s)
        (rationalConfigurationGenericPoint_hbasearith k s) hthree ell σ
    refine ⟨γ, hγ, ?_⟩
    have hψ : ∀ t, geometricProPMetabelianConjugation k κ X f xi ell γ (ψ t) =
        padicPowerHom ell hM (ψ t) (Multiplicative.ofAdd
          (cyclotomicCharacter κ ell σ.toRingEquiv : ℤ_[ell])) := by
      intro t
      refine Eq.mp ?_ (hact t)
      refine congrArg₂ Eq ?_ ?_
      · exact DFunLike.congr rfl rfl
      · exact DFunLike.congr rfl rfl
    intro z hz
    obtain ⟨t, ht⟩ := hJ.ge hz
    change ψ t = z at ht
    rw [← ht]
    exact hψ t
  · let : IsSepClosed Ω := inferInstance
    let : Algebra.IsAlgebraic (RatFunc κ) Ω := inferInstance
    let : Algebra V.toValuationSubring Ω := placeBaseAmbientAlgebra V
    let : IsScalarTower V.toValuationSubring (RatFunc k) Ω := placeBaseAmbientTower V
    let : ∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω :=
      fun p => placeBaseAmbientAlgebra p.val
    let : ∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring (RatFunc κ) Ω :=
      fun p => placeBaseAmbientTower p.val
    let : ∀ p : M.openBoundaryPlaces j, IsScalarTower κ p.val.toValuationSubring Ω :=
      fun p => placeConstantAmbientTower p.val
    have rational : ∀ u : M.openBoundaryPlaces j, ∃ W : Place k (RatFunc k),
        W.IsRational ∧ ∀ a : RatFunc k,
          u.val.ord (algebraMap (RatFunc k) (RatFunc κ) a) = W.ord a :=
      rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s
    have criterion := actual_genusZero_cusp_conjugacy_criterion
        (k := k) (κ := κ) (Ω := Ω) (C := projectiveLineScheme k) (X₁ := X)
        (c := π k 1) (i := i)
        (M := M) (eC := projectiveLineBaseChangeIso k κ)
        (heC := projectiveLineBaseChangeIso_hom_snd k κ)
        (j := j) (hj := hj)
        (hproj := rationalConfigurationBaseChangeChart_comp_comparison_fst k κ s)
        (hbase := rationalConfigurationBaseChangeChart_comp_π k κ s)
        (hfield := hfield) (Q := Q) (V := V) (hV := hV)
        (projectiveLineBaseChangeProjection_denseRange k κ)
        (projectiveLineRatFuncEquiv k) (projectiveLineRatFuncModel_baseChange_hchart k κ)
        v hord (rationalConfigurationGeometricGenericPoint k κ s)
        (rationalConfigurationArithmeticGenericPoint k s)
        (rationalConfigurationGenericPoint_hchartpoint_of_hfield k κ s hfield)
        (rationalConfigurationGenericPoint_hpoint k κ s)
        (rationalConfigurationGenericPoint_hbasearith k s) hthree
        rational (inferInstance : Field.FG k) ell
    dsimp only at criterion
    refine Exists.elim criterion fun x hxAll => ?_
    have hx := hxAll.left
    refine Exists.elim hxAll.right fun σ hσ => ?_
    refine Exists.elim hσ.right fun γ hγAll => ?_
    have hγ := hγAll.left
    have hcrit := hγAll.right
    have hx₀ : (Subgroup.zpowers x).topologicalClosure = I.map gπ.toMonoidHom := hx
    have hx' : (Subgroup.zpowers (toMaxSolvQuot P 2 x)).topologicalClosure = J :=
      (ContinuousMonoidHom.map_closure_zpowers (continuousToMaxSolvQuot P 2) x).symm.trans
        ((congrArg (fun L : Subgroup P => L.map (toMaxSolvQuot P 2)) hx₀).trans hJ'.symm)
    refine ⟨toMaxSolvQuot P 2 x, hx', σ, γ, hγ, ?_⟩
    intro z hz hab
    exact (hcrit z hz).mp hab

end SplitCusp

end AnabelianGeometry.WeightFiltration
