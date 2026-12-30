module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SelectedGenusZeroPeripheralCorrespondence
public import Nyll.AlgebraicCurves.Models.Rational.PuncturedProjectiveLineOriginalFields

/-! # The selected primary classes of the actual original marked models -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc markedCuspSourceCurve
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

variable {k : Type} [Field k] [CharZero k] {X : GenusZeroHyperbolicCurve k}
  {Λ Ω : Type} [Field Λ] [Field Ω] [IsSepClosed Λ] [IsAlgClosed Ω] [IsSepClosed Ω]
  [Algebra X.toScheme.functionField Ω]
  {x : Spec (.of Λ) ⟶ X.toScheme} (P : GenusZeroPeripheralModel X x Ω)

/-- The exact chosen original-curve boundary parameter at the retained marking. -/
def GenusZeroPeripheralModel.retainedBoundaryParameter (ell : ℕ) [Fact ell.Prime]
    (v : (projectiveLineRatFuncModel (AlgebraicClosure k)).openBoundaryPlaces P.chart)
    (a : (primeToRootsSystem (AlgebraicClosure k) (AlgebraicClosure k)).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell)
        (primeToRootsSystem (AlgebraicClosure k) (AlgebraicClosure k)).inverseLimit) :
    (X.metabelianMarking P.arithmeticPoint ell).toMonoidHom.ker := by
  let κ := AlgebraicClosure k
  let M := projectiveLineRatFuncModel κ
  let U := X.geometricScheme
  let j := P.chart
  let : IsOpenImmersion j := P.isOpen
  let : CompactSpace U := P.isCompact
  let : Algebra U.functionField Ω := P.functionAlgebra
  let : Algebra κ Ω := P.coefficientAlgebra
  let : Module.IsTorsionFree U.functionField Ω := DivisionSemiring.to_moduleIsTorsionFree
  let : IsAlgClosure U.functionField Ω := P.functionClosure
  let hj := j.denseRange_of_isOpenImmersion
  let e := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra (RatFunc κ) U.functionField := e.toRingHom.toAlgebra
  let : Algebra (RatFunc κ) Ω := ((algebraMap U.functionField Ω).comp e.toRingHom).toAlgebra
  let : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero U.functionField := Algebra.charZero_of_charZero (R := RatFunc κ)
    (A := U.functionField)
  let : IsAlgClosure (RatFunc κ) Ω := modelFieldChart_isAlgClosure e
  let : IsSepClosure (RatFunc κ) Ω := inferInstance
  let : IsSepClosure U.functionField Ω := inferInstance
  let : IsScalarTower κ (RatFunc κ) Ω := modelFieldChart_coefficient_scalarTower M j hj rfl
    _ P.chartBase P.geometricCoefficient
  let : ∀ w : M.openBoundaryPlaces j, Algebra w.val.toValuationSubring Ω :=
    fun w => ((algebraMap (RatFunc κ) Ω).comp
      (algebraMap w.val.toValuationSubring (RatFunc κ))).toAlgebra
  let : ∀ w : M.openBoundaryPlaces j, IsScalarTower w.val.toValuationSubring (RatFunc κ) Ω :=
    fun _ => IsScalarTower.of_algebraMap_eq' rfl
  let : ∀ w : M.openBoundaryPlaces j, IsScalarTower κ w.val.toValuationSubring Ω :=
    fun w => IsScalarTower.to₁₂₄ κ w.val.toValuationSubring (RatFunc κ) Ω
  let J := P.boundaryPrimeFamily.val
  let : ∀ w : M.openBoundaryPlaces j, (J w).IsMaximal := P.boundaryPrimeFamily.property
  let b := (curveMetabelianBoundaryParameter M j hj rfl J ell v).val
  let A := geometricProPMetabelianKernelEquiv k κ X.toScheme X.toBase
    (U.genericExtensionMorphism Ω) ell
  exact A (b a)

/-- Geometric conjugacies on the chosen original retained parameters give
exact equalities in the primary geometric kernels. -/
theorem retainedBoundaryPrimary_of_conjugacy
    {P Q Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group Γ] [TopologicalSpace Γ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (Φ : OverQuotientEquiv p.toMonoidHom q.toMonoidHom)
    (x : p.toMonoidHom.ker) (y d : q.toMonoidHom.ker)
    (h : MulAut.conj d.val (Φ.val x.val) = y.val) :
    TopologicalAbelianization.congr
        (kernelContinuousMulEquiv Φ.val p.toMonoidHom q.toMonoidHom Φ.property)
        (TopologicalAbelianization.mk _ x) = TopologicalAbelianization.mk _ y := by
  let α := kernelContinuousMulEquiv Φ.val p.toMonoidHom q.toMonoidHom Φ.property
  have h' : d * α x * d⁻¹ = y := Subtype.ext h
  rw [TopologicalAbelianization.congr_apply_mk, ← h', map_mul, map_mul, map_inv,
    mul_comm (TopologicalAbelianization.mk _ d), mul_inv_cancel_right]

/-- The standard normalized model uses the coefficient algebra specified by
its marked original geometric point. -/
theorem rationalConfigurationConstantAmbientAlgebra_eq_of_point
    (L κ Ω : Type) [Field L] [CharZero L] [Field κ] [Field Ω]
    [Algebra L κ] [Algebra.IsAlgebraic L κ] [Infinite L] [Aκ : Algebra κ Ω]
    (s : Finset (Projectivization L (L × L)))
    [Algebra (originalFieldGeometricScheme L κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme L κ s).functionField Ω]
    (h : (originalFieldGeometricScheme L κ s).genericExtensionMorphism Ω ≫
      pullback.fst (specMap L κ) ((rationalConfigurationOpen s).ι ≫ π L 1) = ξ κ Ω) :
    rationalConfigurationConstantAmbientAlgebra L κ s Ω = Aκ := by
  let AK := rationalConfigurationConstantAmbientAlgebra L κ s Ω
  let v := (originalFieldGeometricScheme L κ s).genericExtensionMorphism Ω
  have hCanon := (rationalConfigurationOriginalField_suppliers L κ s Ω).2.2.2.2.2.2.2
  let a : κ →+* Ω := @algebraMap κ Ω _ _ Aκ
  let b : κ →+* Ω := @algebraMap κ Ω _ _ AK
  have hSpec : Spec.map (CommRingCat.ofHom b) = Spec.map (CommRingCat.ofHom a) :=
    hCanon.symm.trans
      ((congrArg (fun d => v ≫ d)
        (rationalConfigurationBaseChangeChart_comp_π L κ s)).trans h)
  have hMap : b = a :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec)
  exact Algebra.algebra_ext _ _ (RingHom.congr_fun hMap)

end AnabelianGeometry.WeightFiltration
