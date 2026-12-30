module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalConfigurationCuspRecognition
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedMetabelianCuspData
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitArithmeticMetabelianIARigidity
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCorrespondence

/-!
# Arithmetic IA rigidity for the literal split rational configuration

All chart, place, scalar-tower and generic-point inputs come from the
original configuration. The hypothesis is the identity map on the
actual geometric pro-p abelianization induced by the original arithmetic
automorphism.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups.Inertia SchemeTheory
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.Completion ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

open scoped RatFunc

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace
  compactMarkedCuspKernel markedCuspSourceSMulRatFunc markedCuspSourceCurve

/-- An arithmetic automorphism of the actual split configuration quotient
acting trivially on the primary geometric abelianization is geometric inner. -/
theorem bare_rationalConfiguration_retainedIA
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ s Ω ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω ell γ)
    (hIA : ∀ a, rationalConfigurationMarkedPrimaryEquiv k κ s s Ω Ω ell Φ hΦ a = a) :
    let r := (rationalConfigurationRetainedProjection k κ s Ω ell).toMonoidHom
    GeometricInnerRelated (OverQuotientEquiv.refl r) (⟨Φ, hΦ⟩ : OverQuotientEquiv r r) := by
  intro r
  let U := originalFieldGeometricScheme k κ s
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
  let v : M.openBoundaryPlaces j := Classical.choice inferInstance
  obtain ⟨V, hV, hord⟩ := rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s v
  have hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hfield : algebraMap (RatFunc κ) U.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  have hthree := rationalConfigurationBoundaryPlaces_card_ge_three k κ s hs
  let P := rationalConfigurationProPGroup k κ s Ω ell
  let e := rationalConfigurationMarkedGeometricEquiv k κ s s Ω Ω ell Φ hΦ
  have hψ (z : MaxSolvQuot P 2) :
      metabelianAbelianProjection P (e z) = metabelianAbelianProjection P z :=
    (metabelianInducedAbelianEquiv_projection e z).symm.trans
      (hIA (metabelianAbelianProjection P z))
  have h := actual_genusZero_arithmeticProPMetabelian_inner_of_IA
    (k := k) (κ := κ) (c := π k 1) (i := (rationalConfigurationOpen s).ι)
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
    (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s)
    (inferInstance : Field.FG k) ell
    (⟨Φ, hΦ⟩ : OverQuotientEquiv r r) hψ
  exact h

end AnabelianGeometry.WeightFiltration
