module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.SplitCoverPrimaryParameter

/-! # The original parameter at the prime used for place-fiber transport -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  absolutePlaceNormalizationAction normalizationCommAlgGaloisAction
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- Every actual original prime whose inertia image is the selected subgroup
computes its metabelian parameter. In particular this applies to the unchanged
prime defining the native deck-equivariant place correspondence. -/
theorem rationalConfigurationMetabelianBoundaryParameter_eq_actual_parameter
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
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
    let : IsSepClosure U.functionField Ω := inferInstance
    let abs := absoluteGenericGaloisToFundamentalGroup U Ω
    let m := proPMetabelianMk ell (rationalConfigurationGeometricGroup k κ s Ω)
    ∀ (Q : Ideal (normalizationCommAlgCat z.toValuationSubring Ω)) (hQ : Q.IsMaximal),
      let : Q.IsMaximal := hQ
      let Qraw : Ideal (integralClosure z.toValuationSubring Ω) := Q
      (Qraw.inertia Gal(Ω/U.functionField)).map abs =
        rationalConfigurationChosenInertia k κ s Ω v →
      ∀ b : (primeToRootsSystem κ κ).inverseLimit,
        m (abs (actualNormalizationInertiaElement z.toValuationSubring U.functionField Ω Q
          (placeInertiaConstantRootsEquiv κ U.functionField Ω z Q b))) =
          (rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω ell v).val
            (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) _) b) := by
  intro U et z coeff char sep abs m Q hQ maxQ Qraw hI b
  let ρ := placeInertiaConstantRootsEquiv κ U.functionField Ω z Q b
  let a := actualNormalizationInertiaElement z.toValuationSubring U.functionField Ω Q ρ
  let T := rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω ell v
  let p := rationalConfigurationProPGroup k κ s Ω ell
  let π := metabelianAbelianProjection p
  have hInertia : a ∈ Qraw.inertia Gal(Ω/U.functionField) :=
    (normalizationCommAlg_inertia_eq_fractionFieldInertia (F := (U.functionField : Type)) Q).le
      ρ.property
  have hChosen : abs a ∈ rationalConfigurationChosenInertia k κ s Ω v :=
    hI.le ⟨a, hInertia, rfl⟩
  have hmem : m (abs a) ∈ rationalConfigurationMetabelianInertia k κ s Ω ell v :=
    ⟨abs a, hChosen, rfl⟩
  obtain ⟨y, hy⟩ := T.property.1.ge hmem
  let q := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) _) b
  have hπ : π (m (abs a)) = rationalConfigurationPrimaryBoundaryHom k κ s Ω ell v q :=
    (metabelianAbelianProjection_apply_mk p
      (rationalConfigurationProPProjection k κ s Ω ell (abs a))).trans
        (rationalConfigurationPrimaryBoundaryHom_eq_actual_parameter k κ s hs Ω ell v Q hQ b)
  have hyq : y = q := T.property.2.2
    ((T.property.2.1 y).symm.trans ((congrArg π hy).trans hπ))
  exact hy.symm.trans (congrArg T.val hyq)

end AnabelianGeometry.WeightFiltration
