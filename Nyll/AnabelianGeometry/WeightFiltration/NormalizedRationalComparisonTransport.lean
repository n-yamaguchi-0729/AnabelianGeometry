module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.CyclicRootAmbientField
public import Nyll.AnabelianGeometry.WeightFiltration.NormalizedRationalAmbientRepointing
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NormalizedConstantCoverCalibration
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryRangeByRetainedComparison

/-! # Two-sided comparison at the common normalized ambient point -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace compactMarkedCuspKernel

section Configuration

variable (k κ : Type) [Field k] [CharZero k] [Field.FG k]
  [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
  (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
  (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
  [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
  [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
  [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
  [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
  (ell : ℕ) [Fact ell.Prime]

/-- A marked retained comparison with a prescribed multiplier on each
actual primary boundary parameter. -/
def RationalConfigurationPrimaryMultiplier
    (β : OverQuotientEquiv
      (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
      (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ t))
    (e : Multiplicative ℤ_[ell] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[ell]ˣ) : Prop :=
  ∀ v (z : ℤ_[ell]),
    rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell β.val β.property
      (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell v (e (Multiplicative.ofAdd z))) =
    rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ ell (τ v)
      (e (Multiplicative.ofAdd (u.val * z)))

omit [Field.FG k] [IsAlgClosure k κ] in
include hs in
private theorem rationalConfiguration_primaryBoundary_range
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell v).toMonoidHom.range =
      rationalConfigurationPrimaryInertia k κ s Ω₁ ell v := by
  let a := rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω₁ ell v
  have h : (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell v).toMonoidHom =
      (metabelianAbelianProjection (rationalConfigurationProPGroup k κ s Ω₁ ell)).toMonoidHom.comp
        a.val.toMonoidHom :=
    MonoidHom.ext fun z => (a.property.2.1 z).symm
  rw [h, MonoidHom.range_comp, a.property.1, rationalConfigurationMetabelianInertia_map_abelian]

omit [Field.FG k] in
include hs ht in
/-- The specified common unit transports the whole primary inertia range. -/
theorem RationalConfigurationPrimaryMultiplier.ranges
    (β : OverQuotientEquiv
      (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
      (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ t))
    (e : Multiplicative ℤ_[ell] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[ell]ˣ)
    (h : RationalConfigurationPrimaryMultiplier k κ s t Ω₁ Ω₂ ell β τ e u) :
    ∀ v, (rationalConfigurationPrimaryInertia k κ s Ω₁ ell v).map
      (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell β.val β.property).toMonoidHom =
      rationalConfigurationPrimaryInertia k κ t Ω₂ ell (τ v) := by
  intro v
  rw [← rationalConfiguration_primaryBoundary_range k κ s hs Ω₁ ell v,
    ← rationalConfiguration_primaryBoundary_range k κ t ht Ω₂ ell (τ v), ← MonoidHom.range_comp]
  ext a
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := e.surjective w
    exact ⟨e (Multiplicative.ofAdd (u.val * Multiplicative.toAdd z)), (h v _).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := e.surjective w
    refine ⟨e (Multiplicative.ofAdd (u⁻¹.val * Multiplicative.toAdd z)), (h v _).trans ?_⟩
    exact congrArg (fun a : ℤ_[ell] =>
      rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ ell (τ v) (e (Multiplicative.ofAdd a)))
      (u.mul_inv_cancel_left (Multiplicative.toAdd z))

omit [Field.FG k] in
include ht in
/-- The common unit is determined on one actual primary boundary parameter. -/
theorem RationalConfigurationPrimaryMultiplier.unit_eq
    (β : OverQuotientEquiv
      (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
      (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ t))
    (e : Multiplicative ℤ_[ell] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
    (u u' : ℤ_[ell]ˣ)
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (h : RationalConfigurationPrimaryMultiplier k κ s t Ω₁ Ω₂ ell β τ e u)
    (h' : RationalConfigurationPrimaryMultiplier k κ s t Ω₁ Ω₂ ell β τ e u') :
    u = u' := by
  have he := (rationalConfigurationMetabelianBoundaryParameter k κ t ht Ω₂ ell (τ v)).property.2.2
    ((h v 1).symm.trans (h' v 1))
  have hCoe : u.val * (1 : ℤ_[ell]) = u'.val * 1 :=
    congrArg (fun z : Multiplicative ℤ_[ell] => Multiplicative.toAdd z) (e.injective he)
  exact Units.ext (by simpa only [mul_one] using hCoe)

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
  [Algebra (originalFieldGeometricScheme k κ t).functionField Ω]
  [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
  [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω]

include hs ht in
/-- Transport the strictly marked retained comparison on both sides to the
same normalized ambient field, preserving the exact cusp correspondence. -/
theorem exists_rationalConfiguration_repointed_comparison
    (β : OverQuotientEquiv
      (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
      (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ t))
    (e : Multiplicative ℤ_[ell] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[ell]ˣ)
    (h : RationalConfigurationPrimaryMultiplier k κ s t Ω₁ Ω₂ ell β τ e u) :
    let δ₁ := rationalConfigurationChosenKummerLabel k κ s Ω *
      (rationalConfigurationChosenKummerLabel k κ s Ω₁)⁻¹
    let δ₂ := rationalConfigurationChosenKummerLabel k κ t Ω *
      (rationalConfigurationChosenKummerLabel k κ t Ω₂)⁻¹
    let u' := cyclotomicCharacter κ ell (δ₂⁻¹).toRingEquiv * u *
      (cyclotomicCharacter κ ell (δ₁⁻¹).toRingEquiv)⁻¹
    ∃ β' : OverQuotientEquiv
        (rationalConfigurationRetainedProjection k κ s Ω ell).toMonoidHom
        (rationalConfigurationRetainedProjection k κ t Ω ell).toMonoidHom,
      RationalConfigurationPrimaryMultiplier k κ s t Ω Ω ell β' τ e u' ∧
      ∀ v, (rationalConfigurationPrimaryInertia k κ s Ω ell v).map
        (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω Ω ell β'.val β'.property).toMonoidHom =
        rationalConfigurationPrimaryInertia k κ t Ω ell (τ v) := by
  intro δ₁ δ₂ u'
  let v₁ := cyclotomicCharacter κ ell (δ₁⁻¹).toRingEquiv
  let v₂ := cyclotomicCharacter κ ell (δ₂⁻¹).toRingEquiv
  obtain ⟨α₁, hα₁⟩ := exists_rationalConfiguration_marked_ambient_repointing k κ s hs Ω₁ Ω ell e
  obtain ⟨α₂, hα₂⟩ := exists_rationalConfiguration_marked_ambient_repointing k κ t ht Ω₂ Ω ell e
  let β' := (α₁.symm.trans β).trans α₂
  have h' : RationalConfigurationPrimaryMultiplier k κ s t Ω Ω ell β' τ e u' := by
    intro v z
    let q₁ := (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
    let q₂ := (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom
    let q₁' := (rationalConfigurationRetainedProjection k κ s Ω ell).toMonoidHom
    let q₂' := (rationalConfigurationRetainedProjection k κ t Ω ell).toMonoidHom
    let E₁ := rationalConfigurationRetainedKernelEquiv k κ s Ω₁ ell
    let E₂ := rationalConfigurationRetainedKernelEquiv k κ t Ω₂ ell
    let E₁' := rationalConfigurationRetainedKernelEquiv k κ s Ω ell
    let E₂' := rationalConfigurationRetainedKernelEquiv k κ t Ω ell
    let a₁ := rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω₁ ell v
    let a₂ := rationalConfigurationMetabelianBoundaryParameter k κ t ht Ω₂ ell (τ v)
    let a₁' := rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω ell v
    let a₂' := rationalConfigurationMetabelianBoundaryParameter k κ t ht Ω ell (τ v)
    let f (w : ℤ_[ell]) := e (Multiplicative.ofAdd w)
    have hβ (w : ℤ_[ell]) :=
      (metabelianPrimaryKernelComparison_apply_iff q₁ q₂ E₁ E₂ β (a₁.val (f w))
        (a₂.val (f (u.val * w)))).mp
        ((congrArg (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell β.val β.property)
          (a₁.property.2.1 (f w))).trans ((h v w).trans (a₂.property.2.1 _).symm))
    have hw := normalized_transport_primary_unit q₁ q₂ q₁' q₂' β α₁ α₂
      (fun w => E₁ (a₁.val (f w))) (fun w => E₂ (a₂.val (f w)))
      (fun w => E₁' (a₁'.val (f w))) (fun w => E₂' (a₂'.val (f w)))
      u v₁ v₂ (hα₁ v) (hα₂ (τ v)) hβ z
    have hz := (metabelianPrimaryKernelComparison_apply_iff q₁' q₂' E₁' E₂' β'
      (a₁'.val (f z)) (a₂'.val (f (u'.val * z)))).mpr hw
    exact (congrArg (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω Ω ell β'.val β'.property)
      (a₁'.property.2.1 (f z))).symm.trans (hz.trans (a₂'.property.2.1 _))
  exact ⟨β', h', RationalConfigurationPrimaryMultiplier.ranges k κ s t hs ht Ω Ω ell β' τ e u' h'⟩

end Configuration

/-- At a shared literal arithmetic label, an identity primary multiplier
reflects to the effective multiplier measured at the original models. -/
theorem normalized_repointing_reflect_unit_one
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] (ell : ℕ) [Fact ell.Prime]
    (native₁ native₂ shared₁ shared₂ : Gal(κ/k)) (u : ℤ_[ell]ˣ)
    (hshared : shared₁ = shared₂)
    (h : cyclotomicCharacter κ ell ((shared₂ * native₂⁻¹)⁻¹).toRingEquiv * u *
      (cyclotomicCharacter κ ell ((shared₁ * native₁⁻¹)⁻¹).toRingEquiv)⁻¹ = 1) :
    cyclotomicCharacter κ ell native₂.toRingEquiv * u *
      (cyclotomicCharacter κ ell native₁.toRingEquiv)⁻¹ = 1 := by
  subst shared₂
  let χ : Gal(κ/k) →* ℤ_[ell]ˣ :=
    { toFun := fun a => cyclotomicCharacter κ ell a.toRingEquiv
      map_one' := map_one _
      map_mul' := fun a b => map_mul (cyclotomicCharacter κ ell) a.toRingEquiv b.toRingEquiv }
  have hInv : (χ ((shared₁ * native₁⁻¹)⁻¹))⁻¹ = χ (shared₁ * native₁⁻¹) := by
    rw [map_inv, inv_inv]
  change χ ((shared₁ * native₂⁻¹)⁻¹) * u * (χ ((shared₁ * native₁⁻¹)⁻¹))⁻¹ = 1 at h
  rw [hInv, normalized_correction_unit] at h
  exact h

end AnabelianGeometry.WeightFiltration
