/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalConfigurationCuspRecognition
public import Nyll.AnabelianGeometry.WeightFiltration.FieldChartBoundaryPrimeFamily
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedAbelianSymmetry
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedPrimaryBoundaryUniqueness
public import Nyll.AnabelianGeometry.CuspidalInertia.PeripheralRangeCorrespondence

/-!
# Boundary correspondence for split marked genus-zero curves

The actual pro-p metabelian arithmetic isomorphism supplies both directions of
recognition on the original split rational configurations. Reparametrization of
the target's function field preserves the specified normalization inertia.
The resulting correspondence is uniquely determined by primary inertia images.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open SchemeTheory EtaleFundamentalGroups.Inertia AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.GeometricFundamentalGroup AnabelianGeometry.CuspidalInertia
open scoped RatFunc

namespace AlgebraicGeometry.ProjSpace

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

section OneConfiguration

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [Infinite k]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]

/-- The actual geometric pro-p quotient of the configuration. -/
abbrev rationalConfigurationProPGroup (ell : ℕ) [Fact ell.Prime] :=
  rationalConfigurationGeometricGroup k κ s Ω ⧸
    proCResidualCore (FiniteGroupClass.pGroup ell) (rationalConfigurationGeometricGroup k κ s Ω)

/-- The geometric fundamental group projection used for the primary boundary ranges. -/
abbrev rationalConfigurationProPProjection (ell : ℕ) [Fact ell.Prime] :
    rationalConfigurationGeometricGroup k κ s Ω →ₜ*
      rationalConfigurationProPGroup k κ s Ω ell :=
  ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup ell) (rationalConfigurationGeometricGroup k κ s Ω))

variable [IsSepClosure k κ] [IsSepClosed Ω]

/-- The arithmetic marking of the original configuration at the specified basepoint. -/
abbrev rationalConfigurationArithmeticProjection :=
  arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1)
    (rationalConfigurationArithmeticBasePoint k κ s Ω)

/-- The actual arithmetic group retaining the pro-p metabelian geometric kernel. -/
abbrev rationalConfigurationArithmeticProPMetabelianGroup (ell : ℕ) [Fact ell.Prime] :=
  ArithmeticProPMetabelianQuotient ell (rationalConfigurationArithmeticProjection k κ s Ω)

/-- The retained Galois marking of the arithmetic pro-p metabelian group. -/
abbrev rationalConfigurationRetainedProjection (ell : ℕ) [Fact ell.Prime] :=
  arithmeticProPMetabelianProjection ell (rationalConfigurationArithmeticProjection k κ s Ω)

end OneConfiguration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower

/-- The original distinguished inertia group, in the actual geometric pro-p abelianization. -/
def rationalConfigurationPrimaryInertia
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [Algebra k κ] [Infinite k]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    Subgroup (TopologicalAbelianization (rationalConfigurationProPGroup k κ s Ω ell)) :=
  (rationalConfigurationChosenInertia k κ s Ω v).map
    ((TopologicalAbelianization.mkₜ _).comp
      (rationalConfigurationProPProjection k κ s Ω ell)).toMonoidHom

variable (k κ : Type) [Field k] [Field κ] [CharZero k] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)

/-- Restrict a marked isomorphism to the original geometric pro-p metabelian kernels. -/
def rationalConfigurationMarkedGeometricEquiv :
    MaxSolvQuot (rationalConfigurationProPGroup k κ s Ω₁ ell) 2 ≃ₜ*
      MaxSolvQuot (rationalConfigurationProPGroup k κ t Ω₂ ell) 2 :=
  let E₁ := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen s : Scheme)
    ((rationalConfigurationOpen s).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω₁) ell
  let E₂ := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen t : Scheme)
    ((rationalConfigurationOpen t).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ t).genericExtensionMorphism Ω₂) ell
  (E₁.trans (kernelContinuousMulEquiv Φ
    (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
    (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom hΦ)).trans E₂.symm

/-- The primary abelian map induced by the original marked arithmetic isomorphism. -/
def rationalConfigurationMarkedPrimaryEquiv :
    TopologicalAbelianization (rationalConfigurationProPGroup k κ s Ω₁ ell) ≃ₜ*
      TopologicalAbelianization (rationalConfigurationProPGroup k κ t Ω₂ ell) :=
  metabelianInducedAbelianEquiv
    (rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ)

omit [CharZero κ] [IsAlgClosed κ] in
/-- Reversing the marked arithmetic isomorphism reverses its primary abelian map. -/
theorem rationalConfigurationMarkedPrimaryEquiv_symm
    (hback : ∀ γ, rationalConfigurationRetainedProjection k κ s Ω₁ ell (Φ.symm γ) =
      rationalConfigurationRetainedProjection k κ t Ω₂ ell γ) :
    rationalConfigurationMarkedPrimaryEquiv k κ t s Ω₂ Ω₁ ell Φ.symm hback =
      (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).symm := by
  let E₁ := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen s : Scheme)
    ((rationalConfigurationOpen s).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω₁) ell
  let E₂ := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen t : Scheme)
    ((rationalConfigurationOpen t).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ t).genericExtensionMorphism Ω₂) ell
  exact metabelianKernelInducedAbelianEquiv_symm Φ
    (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
    (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom hΦ hback E₁ E₂

end AlgebraicGeometry.ProjSpace

namespace AnabelianGeometry.WeightFiltration

open AlgebraicGeometry.ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- Primary inertia distinguishes each boundary place of a split configuration. -/
theorem rationalConfigurationPrimaryInertia_injective
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [Infinite k]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime] :
    Function.Injective (rationalConfigurationPrimaryInertia k κ s Ω ell) := by
  let U := originalFieldGeometricScheme k κ s
  let M := projectiveLineRatFuncModel κ
  let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
  let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
  let : IsSepClosure U.functionField Ω := inferInstance
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure (RatFunc κ) Ω :=
    rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
  let : IsSepClosure (RatFunc κ) Ω := inferInstance
  let : IsCurveOver κ (RatFunc κ) := AlgebraicCurve.instIsCurveOverRatFunc κ
  let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
  let : ∀ p : M.openBoundaryPlaces j, (Q p).IsMaximal := fun p => inferInstance
  have hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hfield : algebraMap (RatFunc κ) U.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  let proj := rationalConfigurationProPProjection k κ s Ω ell
  have hproj : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) proj.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  exact genericPlaceInertia_proPAbelian_range_injective M j hj hfield Q ell proj hproj
    (rationalConfigurationBoundaryPlaces_card_ge_three k κ s hs)

variable (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)

include hs ht in
/-- A marked arithmetic pro-p metabelian isomorphism recognizes every split source cusp. -/
theorem bare_rationalConfiguration_markedPrimaryInertia_recognition :
    ∀ v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s),
      ∃ w : (projectiveLineRatFuncModel κ).openBoundaryPlaces
          (rationalConfigurationBaseChangeChart k κ t),
        (rationalConfigurationPrimaryInertia k κ s Ω₁ ell v).map
            (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom =
          rationalConfigurationPrimaryInertia k κ t Ω₂ ell w := by
  classical
  let U₁ := originalFieldGeometricScheme k κ s
  let U₂ := originalFieldGeometricScheme k κ t
  let M := projectiveLineRatFuncModel κ
  let j₁ : U₁ ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let jt : U₂ ⟶ M.C := rationalConfigurationBaseChangeChart k κ t
  let : IsIntegral (projectiveLineScheme k) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  let : SmoothOfRelativeDimension 1 (π k 1) := projectiveLine_smoothOfRelativeDimension k
  let : GeometricallyIntegral (π k 1) := projectiveSpace_geometricallyIntegral k 1
  let : IsOpenImmersion j₁ := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
  let : QuasiCompact j₁ := inferInstanceAs
    (QuasiCompact (rationalConfigurationBaseChangeChart k κ s))
  let : QuasiSeparated j₁ := inferInstanceAs
    (QuasiSeparated (rationalConfigurationBaseChangeChart k κ s))
  let : IsOpenImmersion jt := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ t))
  let : CharZero U₁.functionField :=
    Algebra.charZero_of_charZero (R := κ) (A := U₁.functionField)
  let : CharZero U₂.functionField :=
    Algebra.charZero_of_charZero (R := κ) (A := U₂.functionField)
  let : IsSepClosure U₁.functionField Ω₁ := inferInstance
  let : IsSepClosure U₂.functionField Ω₂ := inferInstance
  let : Algebra (RatFunc κ) Ω₁ := rationalConfigurationGeometricAmbientAlgebra k κ s Ω₁
  let : Algebra κ Ω₁ := rationalConfigurationConstantAmbientAlgebra k κ s Ω₁
  let : Algebra (RatFunc k) Ω₁ := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω₁
  let : Algebra k Ω₁ := rationalConfigurationBaseAmbientAlgebra k κ s Ω₁
  let : Algebra (RatFunc κ) Ω₂ := rationalConfigurationGeometricAmbientAlgebra k κ t Ω₂
  let : Algebra κ Ω₂ := rationalConfigurationConstantAmbientAlgebra k κ t Ω₂
  obtain ⟨hF₁, hκF₁, hκU₁, hkF₁, hkκ₁, hkkF₁⟩ :=
    rationalConfigurationAmbient_scalarTowers k κ s Ω₁
  let : IsScalarTower (RatFunc κ) U₁.functionField Ω₁ := hF₁
  let : IsScalarTower κ (RatFunc κ) Ω₁ := hκF₁
  let : IsScalarTower κ U₁.functionField Ω₁ := hκU₁
  let : IsScalarTower (RatFunc k) (RatFunc κ) Ω₁ := hkF₁
  let : IsScalarTower k κ Ω₁ := hkκ₁
  let : IsScalarTower k (RatFunc k) Ω₁ := hkkF₁
  have htowers₂ := rationalConfigurationAmbient_scalarTowers k κ t Ω₂
  let : IsScalarTower (RatFunc κ) U₂.functionField Ω₂ := htowers₂.1
  let : IsScalarTower κ (RatFunc κ) Ω₂ := htowers₂.2.1
  let : IsScalarTower κ U₂.functionField Ω₂ := htowers₂.2.2.1
  let : IsAlgClosure (RatFunc κ) Ω₁ :=
    rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω₁
  let : IsAlgClosure (RatFunc κ) Ω₂ :=
    rationalConfigurationAmbient_isAlgClosure_geometric k κ t Ω₂
  let : IsAlgClosure (RatFunc k) Ω₁ :=
    rationalConfigurationAmbient_isAlgClosure_arithmetic k κ s Ω₁
  let : IsSepClosure (RatFunc κ) Ω₁ := inferInstance
  let : IsSepClosure (RatFunc κ) Ω₂ := inferInstance
  let : IsSepClosure (RatFunc k) Ω₁ := inferInstance
  let : IsGalois (RatFunc k) Ω₁ := inferInstance
  let : IsCurveOver κ (RatFunc κ) := AlgebraicCurve.instIsCurveOverRatFunc κ
  let : Finite (M.openBoundaryPlaces j₁) := rationalConfigurationBoundaryPlaces_finite k κ s
  let : Nontrivial (M.openBoundaryPlaces j₁) :=
    rationalConfigurationBoundaryPlaces_nontrivial k κ s hs
  let Q₁ := M.boundaryNormalizationPrimes (Ω := Ω₁) j₁
  let Qt := M.boundaryNormalizationPrimes (Ω := Ω₂) jt
  let : ∀ p, (Q₁ p).IsMaximal := fun p => inferInstance
  let : ∀ q, (Qt q).IsMaximal := fun q => inferInstance
  let et := rationalConfigurationGeometricFieldAlgEquiv k κ t
  let N := rationalConfigurationFunctionFieldModel k κ t
  let j₂ : U₂ ⟶ N.C := rationalConfigurationBaseChangeChart k κ t
  let : IsOpenImmersion j₂ := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ t))
  let : QuasiCompact j₂ := inferInstanceAs
    (QuasiCompact (rationalConfigurationBaseChangeChart k κ t))
  let : QuasiSeparated j₂ := inferInstanceAs
    (QuasiSeparated (rationalConfigurationBaseChangeChart k κ t))
  let : IsCurveOver κ U₂.functionField := rationalConfigurationFunctionField_isCurveOver k κ t
  let E := M.reparametrizeFieldBoundaryEquiv et jt
  obtain ⟨Q₂, hQ₂, hsame⟩ :=
    exists_fieldChart_boundaryNormalizationPrimeFamily_same_inertia
      U₂ et (fun _ => rfl) M jt Qt
  let : ∀ q : N.openBoundaryPlaces j₂, (Q₂ q).IsMaximal := fun q => hQ₂ q
  intro v
  obtain ⟨V, hV, hord⟩ :=
    rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s v
  have hj₁ : DenseRange j₁ := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hj₂ : DenseRange j₂ := rationalConfigurationBaseChangeChart_denseRange k κ t
  have hfield₁ : algebraMap (RatFunc κ) U₁.functionField =
      (j₁.denseFieldMap hj₁).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  have hfield₂ : algebraMap U₂.functionField U₂.functionField =
      (j₂.denseFieldMap hj₂).comp N.ffEquiv.toRingHom :=
    rationalConfigurationFunctionFieldModel_hfield k κ t
  have hthree₁ : 3 ≤ Nat.card (M.openBoundaryPlaces j₁) :=
    rationalConfigurationBoundaryPlaces_card_ge_three k κ s hs
  have hthree₂ : 3 ≤ Nat.card (N.openBoundaryPlaces j₂) := by
    rw [rationalConfigurationFunctionFieldModel_boundary_card]
    exact ht
  obtain ⟨q₂, hrec⟩ := actual_marked_primary_inertia_image_recognition
    k κ (π k 1) (rationalConfigurationOpen s).ι M (projectiveLineBaseChangeIso k κ)
    (projectiveLineBaseChangeIso_hom_snd k κ) j₁ hj₁
    (rationalConfigurationBaseChangeChart_comp_comparison_fst k κ s)
    (rationalConfigurationBaseChangeChart_comp_π k κ s) hfield₁ Q₁ V hV
    (π k 1) (rationalConfigurationOpen t).ι N j₂ hj₂ hfield₂
    (rationalConfigurationBaseChangeChart_comp_π k κ t) Q₂
    (projectiveLineBaseChangeProjection_denseRange k κ)
    (projectiveLineRatFuncEquiv k) (projectiveLineRatFuncModel_baseChange_hchart k κ)
    v hord (rationalConfigurationGeometricGenericPoint k κ s)
    (rationalConfigurationArithmeticGenericPoint k s)
    (rationalConfigurationGenericPoint_hchartpoint_of_hfield k κ s hfield₁)
    (rationalConfigurationGenericPoint_hpoint k κ s)
    (rationalConfigurationGenericPoint_hbasearith k s) hthree₁ hthree₂ ell Φ hΦ
  let w := E.symm q₂
  have htarget : rationalConfigurationChosenInertia k κ t Ω₂ w =
      genericPlaceInertia U₂ q₂.val (Q₂ q₂) := by
    change genericPlaceInertia U₂ w.val (Qt w) = _
    have hvalue := congrArg
      (fun r : N.openBoundaryPlaces j₂ => genericPlaceInertia U₂ r.val (Q₂ r))
      (E.apply_symm_apply q₂)
    exact (hsame w).trans hvalue
  refine ⟨w, ?_⟩
  let π₁ := rationalConfigurationProPProjection k κ s Ω₁ ell
  let π₂ := rationalConfigurationProPProjection k κ t Ω₂ ell
  let α := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
  change ((genericPlaceInertia U₁ v.val (Q₁ v)).map
      ((TopologicalAbelianization.mkₜ _).comp π₁).toMonoidHom).map α.toMonoidHom =
    (rationalConfigurationChosenInertia k κ t Ω₂ w).map
      ((TopologicalAbelianization.mkₜ _).comp π₂).toMonoidHom
  rw [htarget]
  have hcompose := Subgroup.map_map (genericPlaceInertia U₁ v.val (Q₁ v))
    (TopologicalAbelianization.mk (rationalConfigurationProPGroup k κ s Ω₁ ell)) π₁.toMonoidHom
  have hmap := congrArg
    (fun S : Subgroup (TopologicalAbelianization
      (rationalConfigurationProPGroup k κ s Ω₁ ell)) => S.map α.toMonoidHom) hcompose
  exact hmap.symm.trans hrec

include hs ht in
/-- The original marked arithmetic map determines a unique split boundary bijection. -/
theorem bare_rationalConfiguration_markedPrimaryBoundary_equiv :
    ∃! τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t),
      ∀ v, (rationalConfigurationPrimaryInertia k κ s Ω₁ ell v).map
            (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom =
          rationalConfigurationPrimaryInertia k κ t Ω₂ ell (τ v) := by
  let I := rationalConfigurationPrimaryInertia k κ s Ω₁ ell
  let J := rationalConfigurationPrimaryInertia k κ t Ω₂ ell
  let α := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
  have hback := markedEquiv_symm_over_base Φ
    (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
    (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom hΦ
  have hforward := bare_rationalConfiguration_markedPrimaryInertia_recognition
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ
  have hreverse := bare_rationalConfiguration_markedPrimaryInertia_recognition
    k κ t s ht hs Ω₂ Ω₁ ell Φ.symm hback
  rw [rationalConfigurationMarkedPrimaryEquiv_symm k κ s t Ω₁ Ω₂ ell Φ hΦ hback] at hreverse
  exact exists_unique_boundaryRange_equiv_of_bidirectional I J
    (rationalConfigurationPrimaryInertia_injective k κ s hs Ω₁ ell)
    (rationalConfigurationPrimaryInertia_injective k κ t ht Ω₂ ell)
    α.toMulEquiv hforward hreverse

end AnabelianGeometry.WeightFiltration
