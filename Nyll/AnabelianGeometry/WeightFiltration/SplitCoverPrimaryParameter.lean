module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.GeometricNormalizationPrimeTransport
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PlaceInertiaParameterTranslate
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitCoverInertiaParameter
public import Nyll.AnabelianGeometry.ProjectiveLine.RationalConfigurationArithmeticFirst

/-! # The primary parameter at any actual prime of a literal cover cusp -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open scoped RatFunc Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  normalizationCommAlgGaloisAction proCResidualCore_isClosed
  residualQuotient_totallyDisconnectedSpace

/-- The abstract primary parameter is computed by the geometric inertia at
any actual prime of the same literal function-field place. This lets the
localized primes selected by cover transport be used directly. -/
theorem rationalConfigurationPrimaryBoundaryHom_eq_actual_parameter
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
    ∀ (Q : Ideal (normalizationCommAlgCat z.toValuationSubring Ω)) (hQ : Q.IsMaximal)
      (b : (primeToRootsSystem κ κ).inverseLimit),
      let : Q.IsMaximal := hQ
      let ρ := actualNormalizationInertiaElement z.toValuationSubring U.functionField Ω Q
        (placeInertiaConstantRootsEquiv κ U.functionField Ω z Q b)
      TopologicalAbelianization.mk _ (rationalConfigurationProPProjection k κ s Ω ell
          (absoluteGenericGaloisToFundamentalGroup U Ω ρ)) =
        rationalConfigurationPrimaryBoundaryHom k κ s Ω ell v
          (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) _) b) := by
  intro U et z coeff char sep Q hQ b maxQ ρ
  let : IsScalarTower κ U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra z.toValuationSubring U.functionField := Algebra.ofSubsemiring z.toValuationSubring
  let : Algebra z.toValuationSubring Ω := Algebra.ofSubsemiring z.toValuationSubring
  let : IsScalarTower z.toValuationSubring U.functionField Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨Q₀, hQ₀, _, hBase⟩ :=
    rationalConfiguration_exists_functionFieldBoundaryPrime_parameter k κ s hs Ω ell v
  let : Q₀.IsMaximal := hQ₀
  obtain ⟨σ, hσ⟩ := exists_smul_nativeNormalizationPrime_eq z Q₀ Q
  obtain ⟨hQσ, hParam⟩ := placeInertiaConstantRootsEquiv_smul κ U.functionField Ω z Q₀ σ
  let ρ₀ := actualNormalizationInertiaElement z.toValuationSubring U.functionField Ω Q₀
    (placeInertiaConstantRootsEquiv κ U.functionField Ω z Q₀ b)
  have hσρ : ρ = σ * ρ₀ * σ⁻¹ := by
    subst Q
    exact hParam b
  let G := rationalConfigurationGeometricGroup k κ s Ω
  let P := rationalConfigurationProPGroup k κ s Ω ell
  let abs := absoluteGenericGaloisToFundamentalGroup U Ω
  let m := proPMetabelianMk ell G
  let π := ((TopologicalAbelianization.mkₜ P).comp
    (rationalConfigurationProPProjection k κ s Ω ell)).toMonoidHom.comp abs
  have hπ : π ρ = π ρ₀ := by
    rw [hσρ, map_mul, map_mul, map_inv, mul_comm (π σ), mul_inv_cancel_right]
  let B := rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω ell v
  let u := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) _) b
  let a := metabelianAbelianProjection P
  have hB : π ρ₀ = rationalConfigurationPrimaryBoundaryHom k κ s Ω ell v u :=
    (metabelianAbelianProjection_apply_mk P (rationalConfigurationProPProjection k κ s Ω ell
      (abs ρ₀))).symm.trans ((congrArg a (hBase b)).trans (B.property.2.1 u))
  exact hπ.trans hB

/-- The marked native first comparison transports the primary parameters
computed at the same actual localized primes on the literal model charts. -/
theorem rationalConfigurationMarkedFirstPrimaryEquiv_of_actual_parameters
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (β : rationalConfigurationArithmeticProPAbelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPAbelianGroup k κ t Ω₂ ell)
    (hβ : ∀ γ, rationalConfigurationArithmeticProPAbelianProjection k κ t Ω₂ ell (β γ) =
      rationalConfigurationArithmeticProPAbelianProjection k κ s Ω₁ ell γ)
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (w : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t)) :
    let U₁ := originalFieldGeometricScheme k κ s
    let U₂ := originalFieldGeometricScheme k κ t
    let e₁ := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let e₂ := rationalConfigurationGeometricFieldAlgEquiv k κ t
    let z₁ : Place κ U₁.functionField := Place.congrRingEquiv e₁.toRingEquiv e₁.commutes v.val
    let z₂ : Place κ U₂.functionField := Place.congrRingEquiv e₂.toRingEquiv e₂.commutes w.val
    let : CharZero U₁.functionField := Algebra.charZero_of_charZero (R := κ) (A := U₁.functionField)
    let : CharZero U₂.functionField := Algebra.charZero_of_charZero (R := κ) (A := U₂.functionField)
    let : IsSepClosure U₁.functionField Ω₁ := inferInstance
    let : IsSepClosure U₂.functionField Ω₂ := inferInstance
    let abs₁ := absoluteGenericGaloisToFundamentalGroup U₁ Ω₁
    let abs₂ := absoluteGenericGaloisToFundamentalGroup U₂ Ω₂
    let inc₁ := rationalConfigurationGeometricInclusion k κ s Ω₁
    let inc₂ := rationalConfigurationGeometricInclusion k κ t Ω₂
    let m₁ := rationalConfigurationArithmeticProPAbelianMk k κ s Ω₁ ell
    let m₂ := rationalConfigurationArithmeticProPAbelianMk k κ t Ω₂ ell
    let R := (primeToRootsSystem κ κ).inverseLimit
    let q := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) R)
    ∀ (Q₁ : Ideal (normalizationCommAlgCat z₁.toValuationSubring Ω₁)) (hQ₁ : Q₁.IsMaximal)
      (Q₂ : Ideal (normalizationCommAlgCat z₂.toValuationSubring Ω₂)) (hQ₂ : Q₂.IsMaximal)
      (b₁ b₂ : R),
      let : Q₁.IsMaximal := hQ₁
      let : Q₂.IsMaximal := hQ₂
      let ρ₁ := actualNormalizationInertiaElement z₁.toValuationSubring U₁.functionField Ω₁ Q₁
        (placeInertiaConstantRootsEquiv κ U₁.functionField Ω₁ z₁ Q₁ b₁)
      let ρ₂ := actualNormalizationInertiaElement z₂.toValuationSubring U₂.functionField Ω₂ Q₂
        (placeInertiaConstantRootsEquiv κ U₂.functionField Ω₂ z₂ Q₂ b₂)
      β (m₁ (inc₁ (abs₁ ρ₁))) = m₂ (inc₂ (abs₂ ρ₂)) →
      rationalConfigurationMarkedFirstPrimaryEquiv k κ s Ω₁ ell t Ω₂ β hβ
        (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell v (q b₁)) =
      rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ ell w (q b₂) := by
  intro U₁ U₂ e₁ e₂ z₁ z₂ char₁ char₂ sep₁ sep₂ abs₁ abs₂ inc₁ inc₂ m₁ m₂ R q
    Q₁ hQ₁ Q₂ hQ₂ b₁ b₂ max₁ max₂ ρ₁ ρ₂ hmatch
  let α := rationalConfigurationMarkedFirstPrimaryEquiv k κ s Ω₁ ell t Ω₂ β hβ
  have h₁ := rationalConfigurationPrimaryBoundaryHom_eq_actual_parameter
    k κ s hs Ω₁ ell v Q₁ hQ₁ b₁
  have h₂ := rationalConfigurationPrimaryBoundaryHom_eq_actual_parameter
    k κ t ht Ω₂ ell w Q₂ hQ₂ b₂
  have h := rationalConfigurationMarkedFirstPrimaryEquiv_apply_mk
    k κ s Ω₁ ell t Ω₂ β hβ (abs₁ ρ₁) (abs₂ ρ₂) hmatch
  exact (congrArg α h₁.symm).trans (h.trans h₂)

end AnabelianGeometry.WeightFiltration
