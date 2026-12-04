module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedMetabelianBoundaryCommonUnit

/-! # The common inertia scalar for a specified geometric conjugator -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry.ProjSpace AnabelianGeometry.GeometricFundamentalGroup
open EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- Every geometric conjugator matching the two original metabelian inertia
subgroups carries their parameters by the specified primary scalar. -/
theorem rationalConfiguration_metabelianBoundaryParameter_conj_of_primary
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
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
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (w : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t)) :
    let R := (primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    let P₂ := rationalConfigurationProPGroup k κ t Ω₂ ell
    let E := rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
    let α := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
    let b := rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω₁ ell v
    let c := rationalConfigurationMetabelianBoundaryParameter k κ t ht Ω₂ ell w
    ∀ (d : MaxSolvQuot P₂ 2) (x y : R),
      ((rationalConfigurationMetabelianInertia k κ s Ω₁ ell v).map E.toMonoidHom).map
        (MulAut.conj d).toMonoidHom = rationalConfigurationMetabelianInertia k κ t Ω₂ ell w →
      α (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell v x) =
        rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ ell w y →
      d * E (b.val x) * d⁻¹ = c.val y := by
  intro R P₂ E α b c d x y hd hxy
  have hb : b.val x ∈ rationalConfigurationMetabelianInertia k κ s Ω₁ ell v :=
    b.property.1.le ⟨x, rfl⟩
  have hc : d * E (b.val x) * d⁻¹ ∈ rationalConfigurationMetabelianInertia k κ t Ω₂ ell w :=
    hd.le ⟨E (b.val x), ⟨b.val x, hb, rfl⟩, rfl⟩
  obtain ⟨r, hr⟩ := c.property.1.ge hc
  let π := metabelianAbelianProjection P₂
  have habConj (z : MaxSolvQuot P₂ 2) : π (d * z * d⁻¹) = π z := by
    rw [map_mul, map_mul, map_inv, mul_comm (π d), mul_inv_cancel_right]
  have hab : π (c.val r) = rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ ell w y :=
    (congrArg π hr).trans ((habConj _).trans
      ((metabelianInducedAbelianEquiv_projection E (b.val x)).symm.trans
        ((congrArg α (b.property.2.1 x)).trans hxy)))
  have hrq : r = y := c.property.2.2 ((c.property.2.1 r).symm.trans hab)
  exact hr.symm.trans (congrArg c.val hrq)

end AnabelianGeometry.WeightFiltration
