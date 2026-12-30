/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.SchemeTheory.Normalization.OpenGenericExtension
public import Nyll.SchemeTheory.Normalization.Normal
public import Nyll.SchemeTheory.RingTheory.Ramification.NormalizationGaloisInvariant
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Mathlib.RingTheory.Invariant.Profinite
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.Topology.Algebra.MulAction
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers

/-!
# Orbits of actual normalization points over the same base point

Profinite Galois transitivity on primes of the actual invariant integral
closure is transported through the original normalization charts. Thus
points over the same base point differ by an original Galois element,
and the actual first-cover point orbits differ by its original first image.
Transitivity of these geometric point sets is proved here, not assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale SchemeTheory
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

universe u v

attribute [local instance] normalizationCommAlgGaloisAction

/-- Primes of the actual normalization over the same original affine
prime are conjugate under the original absolute Galois action. -/
theorem normalizationPrime_exists_smul_of_base_eq
    (A F Ω : Type u) [CommRing A] [IsIntegrallyClosed A] [Field F] [Field Ω]
    [Algebra A F] [IsFractionRing A F] [Algebra F Ω] [Algebra A Ω]
    [IsScalarTower A F Ω] [IsGalois F Ω]
    (Q Q' : PrimeSpectrum (normalizationCommAlgCat A Ω))
    (h : Q.comap (algebraMap A (normalizationCommAlgCat A Ω)) =
      Q'.comap (algebraMap A (normalizationCommAlgCat A Ω))) :
    ∃ σ : Gal(Ω/F), σ • Q = Q' := by
  let B := normalizationCommAlgCat A Ω
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/F) B :=
    continuousSMul_iff_stabilizer_isOpen.mpr
      (normalizationCommAlg_fixedSet_isOpen_krull A F Ω)
  have : Algebra.IsInvariant A B Gal(Ω/F) :=
    integralClosure_isInvariant_of_isGalois A F Ω
  have : SMulCommClass Gal(Ω/F) A B := by
    constructor
    intro σ a b
    simp only [Algebra.smul_def]
    rw [smul_mul']
    exact congrArg (fun t : B => t * (σ • b))
      (DFunLike.congr_fun (normalizationCommAlg_action_comp_coefficient A F Ω σ) a)
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := A) (B := B) (G := Gal(Ω/F)) Q.asIdeal Q'.asIdeal
    (congrArg PrimeSpectrum.asIdeal h)
  exact ⟨σ, PrimeSpectrum.ext hσ.symm⟩

variable {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j] (Ω : Type u) [Field Ω]
  [Algebra U.functionField Ω] [Algebra.IsAlgebraic U.functionField Ω]

/-- An original affine chart intertwines the native prime action with the
actual left action on absolute-normalization points. -/
theorem openGenericNormalizationChart_smul
    (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V] :
    let : Algebra Γ(X, V) U.functionField :=
      j.functionFieldAlgebraOfIsOpenImmersionAffine V
    let : IsFractionRing Γ(X, V) U.functionField :=
      j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
    let : Algebra X.functionField Ω :=
      ((algebraMap U.functionField Ω).comp
        j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
    let : Algebra Γ(X, V) Ω := X.affineExtensionAlgebra V Ω
    let : IsScalarTower Γ(X, V) U.functionField Ω :=
      j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
    ∀ (σ : Gal(Ω/U.functionField))
      (Q : PrimeSpectrum (normalizationCommAlgCat Γ(X, V) Ω)),
      openGenericNormalizationChart j Ω V hV (σ • Q) =
        openGenericNormalizationEndomorphism j Ω σ⁻¹
          (openGenericNormalizationChart j Ω V hV Q) := by
  intro instAF instFrac instXΩ instAΩ instTower σ Q
  have hcoeff : ((σ⁻¹).restrictScalars Γ(X, V)).mapIntegralClosure.toRingHom =
      MulSemiringAction.toRingHom Gal(Ω/U.functionField)
        (normalizationCommAlgCat Γ(X, V) Ω) σ⁻¹ := by
    apply RingHom.ext
    intro b
    apply Subtype.ext
    exact DFunLike.congr_fun
      (normalizationCommAlg_action_comp_inclusion Γ(X, V) U.functionField Ω σ⁻¹) b
  have hprime : PrimeSpectrum.comap
      ((σ⁻¹).restrictScalars Γ(X, V)).mapIntegralClosure.toRingHom Q = σ • Q := by
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.asIdeal_smul, Ideal.pointwise_smul_eq_comap, hcoeff]
    rfl
  have hchart := congrArg (fun f => f Q)
    (openGenericNormalizationChart_endomorphism j Ω V hV σ⁻¹)
  change openGenericNormalizationChart j Ω V hV
      (PrimeSpectrum.comap ((σ⁻¹).restrictScalars Γ(X, V)).mapIntegralClosure.toRingHom Q) =
        openGenericNormalizationEndomorphism j Ω σ⁻¹
          (openGenericNormalizationChart j Ω V hV Q) at hchart
  rw [hprime] at hchart
  exact hchart

variable [IsNormalIntegral X] [IsSepClosure U.functionField Ω]

/-- Original absolute-normalization points over the same original base
point differ by an element of the same absolute Galois group. -/
theorem exists_openGenericNormalizationPoint_smul_eq
    (z z' : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hbase : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z =
      (U.genericExtensionMorphism Ω ≫ j).fromNormalization z') :
    let _ := openGenericNormalizationPointAction j Ω
    ∃ σ : Gal(Ω/U.functionField), σ • z = z' := by
  intro action
  let x := (U.genericExtensionMorphism Ω ≫ j).fromNormalization z
  let V := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hV : IsAffineOpen V := isAffineOpen_opensRange (X.affineCover.f _)
  have hx : x ∈ V := X.affineCover.covers x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have hx' : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z' ∈ V := hbase ▸ hx
  let : Algebra Γ(X, V) U.functionField :=
    j.functionFieldAlgebraOfIsOpenImmersionAffine V
  have : IsFractionRing Γ(X, V) U.functionField :=
    j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
  let : Algebra X.functionField Ω :=
    ((algebraMap U.functionField Ω).comp
      j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
  let : Algebra Γ(X, V) Ω := X.affineExtensionAlgebra V Ω
  have : IsScalarTower Γ(X, V) U.functionField Ω :=
    j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
  have : IsIntegrallyClosed Γ(X, V) := IsNormalIntegral.affine_isIntegrallyClosed V hV
  obtain ⟨Q, hQ, hQbase⟩ := exists_openGenericNormalizationChart_point j Ω V hV z hx
  obtain ⟨Q', hQ', hQ'base⟩ := exists_openGenericNormalizationChart_point j Ω V hV z' hx'
  have hunder : Q.comap (algebraMap Γ(X, V) (normalizationCommAlgCat Γ(X, V) Ω)) =
      Q'.comap (algebraMap Γ(X, V) (normalizationCommAlgCat Γ(X, V) Ω)) :=
    hQbase.trans ((congrArg hV.primeIdealOf (Subtype.ext hbase)).trans hQ'base.symm)
  obtain ⟨σ, hσ⟩ := normalizationPrime_exists_smul_of_base_eq Γ(X, V) U.functionField Ω
    Q Q' hunder
  refine ⟨σ, ?_⟩
  change openGenericNormalizationEndomorphism j Ω σ⁻¹ z = z'
  have hchart := openGenericNormalizationChart_smul j Ω V hV σ Q
  have horbit := congrArg
    (fun R : PrimeSpectrum (normalizationCommAlgCat Γ(X, V) Ω) =>
      openGenericNormalizationChart j Ω V hV R) hσ
  exact (congrArg (fun t => openGenericNormalizationEndomorphism j Ω σ⁻¹ t) hQ).symm.trans
    (hchart.symm.trans (horbit.trans hQ'))

variable [IsNormalIntegral U] [IsSepClosed Ω]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)

/-- The actual first-cover point space is transitive over each original base
point, using the original first image of an actual Galois displacement. -/
theorem firstCoverNormalizationPoint_exists_smul_of_base_eq
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hbase : firstCoverNormalizationBase j Ω π x = firstCoverNormalizationBase j Ω π y) :
    ∃ p : ProCGroups.Abelian.ArithmeticFirstQuotient π.toMonoidHom.ker, p • x = y := by
  obtain ⟨z, rfl⟩ : ∃ z, firstCoverNormalizationPointMk j Ω π z = x :=
    Quotient.exists_rep x
  obtain ⟨z', rfl⟩ : ∃ z', firstCoverNormalizationPointMk j Ω π z' = y :=
    Quotient.exists_rep y
  obtain ⟨σ, hσ⟩ := exists_openGenericNormalizationPoint_smul_eq j Ω z z' hbase
  refine ⟨firstNormalizationGaloisMap Ω π σ, ?_⟩
  rw [firstCoverNormalizationPointAction_mk]
  exact congrArg (firstCoverNormalizationPointMk j Ω π) hσ

end EtaleFundamentalGroups.Inertia
