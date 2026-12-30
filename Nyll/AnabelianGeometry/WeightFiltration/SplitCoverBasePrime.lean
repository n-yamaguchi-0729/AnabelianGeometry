module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.FieldChartBoundaryPrimeFamily
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.EtaleFundamentalGroups.Inertia.MarkedNormalizationPlaceFiber
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCorrespondence

/-!
# The actual base place prime of a split marked cusp

Moving from the rational chart to the literal function field retains the
original valuation and a normalization prime with the same inertia image.
The latter is expressed in the original absolute generic Galois group.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  absolutePlaceNormalizationAction

/-- The specified split cusp has a prime in the literal function-field
normalization whose inertia image is its original chosen geometric inertia. -/
theorem rationalConfiguration_exists_functionFieldBoundaryPrime
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [Infinite k]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let U := originalFieldGeometricScheme k κ s
    let M := projectiveLineRatFuncModel κ
    let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
    let et := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let z := (M.reparametrizeFieldBoundaryEquiv et j v).val
    let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
    let : IsSepClosure U.functionField Ω := inferInstance
    ∃ Q : Ideal (integralClosure z.toValuationSubring Ω), Q.IsMaximal ∧
      (Q.inertia Gal(Ω/U.functionField)).map (absoluteGenericGaloisToFundamentalGroup U Ω) =
        rationalConfigurationChosenInertia k κ s Ω v := by
  intro U M j et z charZero sepClosure
  let : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure (RatFunc κ) Ω :=
    rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
  let : IsSepClosure (RatFunc κ) Ω := inferInstance
  let Q₀ := M.boundaryNormalizationPrimes (Ω := Ω) j
  let : ∀ w : M.openBoundaryPlaces j, (Q₀ w).IsMaximal := fun w => inferInstance
  obtain ⟨QF, hQF, hsame⟩ :=
    exists_fieldChart_boundaryNormalizationPrimeFamily_same_inertia U et (fun _ => rfl) M j Q₀
  let w := M.reparametrizeFieldBoundaryEquiv et j v
  let Q : Ideal (normalizationCommAlgCat z.toValuationSubring Ω) := QF w
  have hQ : Q.IsMaximal := hQF w
  have hc : rationalConfigurationChosenInertia k κ s Ω v =
      genericPlaceInertia U v.val (Q₀ v) := rfl
  have hsame' : genericPlaceInertia U v.val (Q₀ v) = genericPlaceInertia U z Q := hsame v
  have habs := genericPlaceInertia_eq_absoluteInertiaImage U z Q
  have hain := normalizationCommAlg_inertia_eq_fractionFieldInertia
    (F := (U.functionField : Type)) Q
  refine ⟨Q, hQ, ?_⟩
  exact (congrArg (fun J : Subgroup Gal(Ω/U.functionField) =>
    J.map (absoluteGenericGaloisToFundamentalGroup U Ω)) hain.symm).trans
      (habs.symm.trans (hc.trans hsame').symm)

end AnabelianGeometry.WeightFiltration
