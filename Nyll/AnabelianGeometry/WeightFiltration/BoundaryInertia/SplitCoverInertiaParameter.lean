module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FieldChartInertiaParameter
public import Nyll.AnabelianGeometry.WeightFiltration.SplitCoverBasePrime
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedMetabelianBoundaryCommonUnit

/-! # The actual parameter at the base prime of the split cover -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open scoped RatFunc Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace
  absolutePlaceNormalizationAction normalizationCommAlgGaloisAction

/-- The translated normalization prime gives the actual chosen inertia and
its actual metabelian parameter, evaluated on each original roots element. -/
theorem rationalConfiguration_exists_functionFieldBoundaryPrime_parameter
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [Infinite k]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let U := originalFieldGeometricScheme k κ s
    let et := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let z : Place κ U.functionField := Place.congrRingEquiv et.toRingEquiv et.commutes v.val
    let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
    let : IsSepClosure U.functionField Ω := inferInstance
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    ∃ (Q : Ideal (normalizationCommAlgCat z.toValuationSubring Ω)) (hQ : Q.IsMaximal),
      let : Q.IsMaximal := hQ
      let Qraw : Ideal (integralClosure z.toValuationSubring Ω) := Q
      (Qraw.inertia Gal(Ω/U.functionField)).map (absoluteGenericGaloisToFundamentalGroup U Ω) =
        rationalConfigurationChosenInertia k κ s Ω v ∧
      ∀ b : (primeToRootsSystem κ κ).inverseLimit,
        proPMetabelianMk ell (rationalConfigurationGeometricGroup k κ s Ω)
          (absoluteGenericGaloisToFundamentalGroup U Ω
            (actualNormalizationInertiaElement z.toValuationSubring U.functionField Ω Q
              (placeInertiaConstantRootsEquiv κ U.functionField Ω z Q b))) =
          (rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω ell v).val
            (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) _) b) := by
  intro U et z charZero sepClosure constantAlgebra
  let M := projectiveLineRatFuncModel κ
  let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra z.toValuationSubring U.functionField := Algebra.ofSubsemiring z.toValuationSubring
  let : Algebra z.toValuationSubring Ω := Algebra.ofSubsemiring z.toValuationSubring
  let : IsScalarTower z.toValuationSubring U.functionField Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsAlgClosure (RatFunc κ) Ω := rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
  let : IsSepClosure (RatFunc κ) Ω := inferInstance
  let : IsCurveOver κ (RatFunc κ) := AlgebraicCurve.instIsCurveOverRatFunc κ
  let : Finite (M.openBoundaryPlaces j) := rationalConfigurationBoundaryPlaces_finite k κ s
  let Q₀ := M.boundaryNormalizationPrimes (Ω := Ω) j
  let : ∀ w : M.openBoundaryPlaces j, (Q₀ w).IsMaximal := fun w => inferInstance
  obtain ⟨Q, hQ, hparam⟩ := exists_fieldChart_normalizationPrime_same_parameter
    κ (RatFunc κ) U.functionField Ω et (fun _ => rfl) v.val (Q₀ v)
  let : Q.IsMaximal := hQ
  refine ⟨Q, hQ, ?_⟩
  have hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hf : algebraMap (RatFunc κ) U.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  have hsurj : Function.Surjective (algebraMap (RatFunc κ) U.functionField) := et.surjective
  let E := AlgEquiv.extendScalarsHomOfSurjective (A := Ω) hsurj
  let abs := absoluteGenericGaloisToFundamentalGroup U Ω
  let B := boundaryPlaceInertiaLift M j hj hf Q₀ v
  let c := placeInertiaConstantRootsEquiv κ U.functionField Ω z Q
  let a := placeInertiaConstantRootsEquiv κ (RatFunc κ) Ω v.val (Q₀ v)
  let u := actualNormalizationInertiaElement z.toValuationSubring U.functionField Ω Q
  let r := actualNormalizationInertiaElement v.val.toValuationSubring (RatFunc κ) Ω (Q₀ v)
  have hb (b : (primeToRootsSystem κ κ).inverseLimit) : abs (u (c b)) = B b := by
    have hEq : u (c b) = E (r (a b)) := by
      apply E.symm.injective
      change (u (c b)).restrictScalars (RatFunc κ) = E.symm (E (r (a b)))
      exact (hparam b).trans (E.symm_apply_apply _).symm
    have hc : B b = abs (E (r (a b))) := by
      have hd := absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω
      exact (congrArg (fun f => f (E (r (a b)))) hd).symm
    exact (congrArg abs hEq).trans hc.symm
  have hB : B.toMonoidHom.range = rationalConfigurationChosenInertia k κ s Ω v :=
    boundaryPlaceInertiaLift_range M j hj hf Q₀ v
  let I := Q.inertia Gal(Ω/U.functionField)
  let i := abs.comp I.subtype
  have hc : i.comp c.toMonoidHom = B.toMonoidHom := MonoidHom.ext hb
  have htop : c.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr c.surjective
  have hIc : (i.comp c.toMonoidHom).range = i.range :=
    (MonoidHom.range_comp i c.toMonoidHom).trans
      ((congrArg (fun H : Subgroup I => H.map i) htop).trans (Subgroup.map_top i))
  have hIm : i.range = I.map abs := (MonoidHom.range_comp abs I.subtype).trans
    (congrArg (fun H : Subgroup Gal(Ω/U.functionField) => H.map abs) I.range_subtype)
  have hI : I.map abs = B.toMonoidHom.range :=
    hIm.symm.trans (hIc.symm.trans (congrArg MonoidHom.range hc))
  let m := proPMetabelianMk ell (rationalConfigurationGeometricGroup k κ s Ω)
  refine ⟨?_, fun b => congrArg m (hb b)⟩
  have hRaw := normalizationCommAlg_inertia_eq_fractionFieldInertia
    (F := (U.functionField : Type)) Q
  exact (congrArg (fun H : Subgroup Gal(Ω/U.functionField) => H.map abs) hRaw.symm).trans
    (hI.trans hB)

end AnabelianGeometry.WeightFiltration
