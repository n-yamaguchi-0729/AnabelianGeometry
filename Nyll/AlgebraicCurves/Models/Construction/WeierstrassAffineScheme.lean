/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionTopologicalKrullDimPreimageSingletonEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothSmoothOfRelativeDimension
public import Nyll.SchemeTheory.RingTheory.Dimension.IdealHeightAddKrullDimensionQuotientEqKrullDimension
public import Nyll.SchemeTheory.RingTheory.Smooth.SmoothQuadraticPolynomialCover

/-! # The smooth affine scheme of a Weierstrass equation -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace
open scoped nonZeroDivisors

namespace WeierstrassCurve

universe u

variable {K : Type u} [Field K]

/-- The actual affine scheme with coordinate ring `K[x,y]/(W(x,y))`. -/
abbrev affineScheme (W : WeierstrassCurve K) : Scheme.{u} :=
  Spec (.of W.toAffine.CoordinateRing)

/-- The coefficient morphism of the affine Weierstrass scheme. -/
abbrev affineSchemeToBase (W : WeierstrassCurve K) : W.affineScheme ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K W.toAffine.CoordinateRing))

/-- The fraction field in Mathlib's Weierstrass model is the function field
of this affine scheme, with its literal coordinate-ring map. -/
def affineSchemeFunctionFieldEquiv (W : WeierstrassCurve K) :
    let R := CommRingCat.of W.toAffine.CoordinateRing
    let _ : IsDomain R := inferInstanceAs (IsDomain W.toAffine.CoordinateRing)
    let _ : Algebra R (Spec R).functionField :=
      AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec R
    W.toAffine.FunctionField ≃ₐ[R] (Spec R).functionField := by
  intro R hD hA
  let : IsFractionRing R (Spec R).functionField := functionField_isFractionRing_of_affine R
  exact IsLocalization.algEquiv R⁰ _ _

/-- The branch cubic of a Weierstrass equation with vanishing mixed and linear
terms in `y`. -/
def affineBranchCubic (W : WeierstrassCurve K) : Cubic K :=
  ⟨1, W.a₂, W.a₄, W.a₆⟩

/-- The discriminant of the Weierstrass equation is sixteen times the
branch cubic discriminant when `a₁ = a₃ = 0`. -/
theorem discriminant_eq_branchCubic_discr (W : WeierstrassCurve K)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) : W.Δ = 16 * W.affineBranchCubic.discr := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, affineBranchCubic, Cubic.discr, h₁, h₃]
  ring

/-- The branch polynomial of the elliptic Weierstrass equation is separable. -/
theorem separable_affineBranchCubic (W : WeierstrassCurve K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) : W.affineBranchCubic.toPoly.Separable := by
  let P := W.affineBranchCubic
  let i := algebraMap K (AlgebraicClosure K)
  have hlead : P.a ≠ 0 := one_ne_zero
  have hP : P.toPoly ≠ 0 := Cubic.ne_zero_of_a_ne_zero hlead
  have hd : P.discr ≠ 0 := by
    intro he
    exact W.isUnit_Δ.ne_zero (by rw [W.discriminant_eq_branchCubic_discr h₁ h₃, he, mul_zero])
  have hs : (P.toPoly.map i).Splits := IsAlgClosed.splits _
  have hn : (P.toPoly.map i).roots.Nodup := by
    rw [← Cubic.map_roots]
    exact (Cubic.discr_ne_zero_iff_roots_nodup hlead hs).mp hd
  exact (Polynomial.separable_map i).mp
    ((Polynomial.nodup_roots_iff_of_splits (Polynomial.map_ne_zero hP) hs).mp hn)

/-- The affine Weierstrass scheme is smooth when its equation is elliptic
and `a₁ = a₃ = 0` in characteristic different from two. -/
theorem smooth_affineSchemeToBase (W : WeierstrassCurve K) [W.IsElliptic]
    (h₂ : (2 : K) ≠ 0) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    Smooth W.affineSchemeToBase := by
  have hpoly : W.toAffine.polynomial = X ^ 2 - C W.affineBranchCubic.toPoly := by
    simp only [Affine.polynomial, affineBranchCubic, Cubic.toPoly, h₁, h₃, map_zero, zero_mul,
      add_zero, map_one, one_mul]
  have hSq := Algebra.smooth_adjoinRoot_X_sq_sub_C_of_separable h₂ _
    (W.separable_affineBranchCubic h₁ h₃)
  let : Algebra.Smooth K (AdjoinRoot ((X : K[X][X]) ^ 2 - C W.affineBranchCubic.toPoly)) := hSq
  have hSmooth : Algebra.Smooth K W.toAffine.CoordinateRing :=
    Algebra.Smooth.of_equiv (AdjoinRoot.algEquivOfEq K _ _ hpoly.symm)
  rw [affineSchemeToBase, HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]
  exact hSmooth

open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs in
private theorem ringKrullDim_coordinateRing (W : WeierstrassCurve K) :
    ringKrullDim W.toAffine.CoordinateRing = 1 := by
  let : Module.Finite K[X] W.toAffine.CoordinateRing :=
    Module.Finite.of_basis (Affine.CoordinateRing.basis W.toAffine)
  open Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType.P2mDimFormula in
  have hd := ringKrullDim_eq_of_isIntegral_of_injective
      (R := K[X]) (S := W.toAffine.CoordinateRing)
      (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing)
  rw [← hd, Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- The affine Weierstrass scheme is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_affineSchemeToBase (W : WeierstrassCurve K)
    [W.IsElliptic] (h₂ : (2 : K) ≠ 0) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    SmoothOfRelativeDimension 1 W.affineSchemeToBase := by
  let : Smooth W.affineSchemeToBase := W.smooth_affineSchemeToBase h₂ h₁ h₃
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace
    W.affineSchemeToBase
  let : SmoothOfRelativeDimension n W.affineSchemeToBase := hn
  let pt : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  have hpre : W.affineSchemeToBase.base ⁻¹' {pt} = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    exact Subsingleton.elim (W.affineSchemeToBase.base x) pt
  have hne : (W.affineSchemeToBase.base ⁻¹' {pt}).Nonempty := by
    rw [hpre]
    exact Set.univ_nonempty
  have he := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq
    W.affineSchemeToBase n pt hne
  rw [hpre, IsHomeomorph.topologicalKrullDim_eq _
    (Homeomorph.Set.univ W.affineScheme).isHomeomorph] at he
  change topologicalKrullDim (PrimeSpectrum W.toAffine.CoordinateRing) = _ at he
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_coordinateRing] at he
  have hn1 : n = 1 := by exact_mod_cast he.symm
  exact hn1 ▸ hn

end WeierstrassCurve
