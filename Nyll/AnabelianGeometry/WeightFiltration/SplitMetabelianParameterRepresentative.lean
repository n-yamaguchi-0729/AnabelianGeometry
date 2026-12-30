module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedMetabelianBoundaryCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.SplitPrimaryCharacterLift

/-! # Original representatives of the split metabelian boundary parameters -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

open scoped RatFunc

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc markedCuspSourceCurve
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- The primary split inertia parameter is evaluated on the original
geometric inertia element, after applying the original arithmetic quotient. -/
theorem rationalConfigurationMetabelianBoundaryParameter_arithmetic_mk
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [Infinite k]
    [IsSepClosure k κ]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [IsSepClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let U := originalFieldGeometricScheme k κ s
    let M := projectiveLineRatFuncModel κ
    let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
    let _AFU : Algebra (RatFunc κ) U.functionField :=
      rationalConfigurationGeometricFieldAlgebra k κ s
    let _AKU : Algebra κ U.functionField :=
      rationalConfigurationGeometricConstantAlgebra k κ s
    let _A := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
    let _AK := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let _hF : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let _hK : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
    let _hchar : CharZero U.functionField :=
      Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
    let _hAlg : IsAlgClosure (RatFunc κ) Ω :=
      rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
    let _hSep : IsSepClosure (RatFunc κ) Ω := inferInstance
    let _hSepU : IsSepClosure U.functionField Ω := inferInstanceAs
      (IsSepClosure (originalFieldGeometricScheme k κ s).functionField Ω)
    let _hj : IsOpenImmersion j :=
      inferInstanceAs (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
    let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
    let _hQ : ∀ w : M.openBoundaryPlaces j, (Q w).IsMaximal := fun _ => inferInstance
    let I := boundaryPlaceInertiaLift M j (rationalConfigurationBaseChangeChart_denseRange k κ s)
      (rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s) Q v
    let R := proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    let B := rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω ell v
    let E := rationalConfigurationRetainedKernelEquiv k κ s Ω ell
    let q := rationalConfigurationArithmeticProjection k κ s Ω
    ∀ t, (E (B.val (QuotientGroup.mk' R t))).val =
      arithmeticProPMetabelianMk ell q (rationalConfigurationGeometricInclusion k κ s Ω (I t)) := by
  intro U M j AFU AKU A AK hF hK hchar hAlg hSep hSepU hj Q hQ I R B E q t
  have hB : B.val (QuotientGroup.mk' R t) =
      proPMetabelianMk ell (rationalConfigurationGeometricGroup k κ s Ω) (I t) := rfl
  exact (congrArg (fun w => (E w).val) hB).trans
    (geometricProPMetabelianKernelEquiv_apply_mk k κ (rationalConfigurationOpen s : Scheme)
      ((rationalConfigurationOpen s).ι ≫ π k 1) (U.genericExtensionMorphism Ω) ell (I t))

end AnabelianGeometry.WeightFiltration
