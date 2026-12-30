module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.CyclicPrimaryUnitParameters
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedMetabelianBoundaryCommonUnit

/-! # The unit with the conjugator of the fixed place match -/

@[expose] public section

noncomputable section

open AlgebraicGeometry.ProjSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.FiniteStepSolvableQuotients
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- The original primary comparison acts on the two boundary parameters by
one specified p-adic unit, in their given common roots coordinates. -/
def RationalConfigurationBoundaryUnit
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (p : ℕ) [Fact p.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ p ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ p)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ p (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ p γ)
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (w : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t))
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[p]ˣ) : Prop :=
  ∀ z : ℤ_[p], rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ p Φ hΦ
      (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ p v (e (Multiplicative.ofAdd z))) =
    rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ p w
      (e (Multiplicative.ofAdd ((u : ℤ_[p]) * z)))

/-- The same conjugator used to construct the original place match carries
the literal metabelian parameters by the recovered primary unit. -/
theorem rationalConfiguration_originalCyclicBoundaryUnit_of_primary
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (p : ℕ) [Fact p.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ p ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ p)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ p (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ p γ)
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (w : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t)) :
    let R := (primeToRootsSystem κ κ).inverseLimit
    let Q := R ⧸ proCResidualCore (FiniteGroupClass.pGroup p) R
    let E := rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ p Φ hΦ
    let P := rationalConfigurationProPGroup k κ t Ω₂ p
    let B := rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω₁ p v
    let C := rationalConfigurationMetabelianBoundaryParameter k κ t ht Ω₂ p w
    ∀ (d : MaxSolvQuot P 2),
      ((rationalConfigurationMetabelianInertia k κ s Ω₁ p v).map E.toMonoidHom).map
          (MulAut.conj d).toMonoidHom = rationalConfigurationMetabelianInertia k κ t Ω₂ p w →
    ∀ (e : Multiplicative ℤ_[p] ≃ₜ* Q) (u : ℤ_[p]ˣ),
      RationalConfigurationBoundaryUnit k κ s t Ω₁ Ω₂ p Φ hΦ v w e u →
        ∀ z : Q, d * E (B.val z) * d⁻¹ = C.val (primaryRootsPadicUnitMulEquiv κ p e u z) := by
  intro R Q E P B C d hd e u hμ z
  unfold RationalConfigurationBoundaryUnit at hμ
  obtain ⟨a, rfl⟩ := e.surjective z
  let a' := a.toAdd
  let z₁ := e (Multiplicative.ofAdd a')
  let z₂ := e (Multiplicative.ofAdd ((u : ℤ_[p]) * a'))
  have hB : B.val z₁ ∈ rationalConfigurationMetabelianInertia k κ s Ω₁ p v :=
    B.property.1.le ⟨z₁, rfl⟩
  have hC : d * E (B.val z₁) * d⁻¹ ∈ rationalConfigurationMetabelianInertia k κ t Ω₂ p w :=
    hd.le ⟨E (B.val z₁), ⟨B.val z₁, hB, rfl⟩, rfl⟩
  obtain ⟨r, hr⟩ := C.property.1.ge hC
  let π := metabelianAbelianProjection P
  have hConj (x : MaxSolvQuot P 2) : π (d * x * d⁻¹) = π x := by
    rw [map_mul, map_mul, map_inv, mul_comm (π d), mul_inv_cancel_right]
  have hClass : π (C.val r) = rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ p w z₂ := by
    calc
      π (C.val r) = π (d * E (B.val z₁) * d⁻¹) := congrArg π hr
      _ = π (E (B.val z₁)) := hConj _
      _ = rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ p Φ hΦ
          (metabelianAbelianProjection _ (B.val z₁)) :=
        (metabelianInducedAbelianEquiv_projection E (B.val z₁)).symm
      _ = _ := (congrArg (rationalConfigurationMarkedPrimaryEquiv
          k κ s t Ω₁ Ω₂ p Φ hΦ) (B.property.2.1 z₁)).trans (hμ a')
  have hEq : r = z₂ := C.property.2.2 ((C.property.2.1 r).symm.trans hClass)
  have hz := primaryRootsPadicUnitMulEquiv_apply κ p e u a'
  exact hr.symm.trans (congrArg C.val (hEq.trans hz.symm))

end AnabelianGeometry.WeightFiltration
