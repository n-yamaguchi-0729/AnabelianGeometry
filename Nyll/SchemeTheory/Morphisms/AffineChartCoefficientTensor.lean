/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.SectionsBaseChange
public import Nyll.SchemeTheory.Morphisms.AffineChartPullback
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect

/-! # Literal scalar extension on affine chart algebras -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- The section algebra of an affine chart after coefficient extension
is its actual tensor product, with the specified restricted map on sections. -/
theorem exists_affineChartTensorEquiv_of_isPullback
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of S))
    (φ : Y ⟶ X) (hφ : IsPullback φ d c (Spec.algebraMap R S))
    (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : V = φ ⁻¹ᵁ U) :
    let : Algebra R Γ(X, U) := algebraOfHom c U
    let : Algebra S Γ(Y, V) := algebraOfHom d V
    IsAffineOpen V ∧ ∃ e : S ⊗[R] Γ(X, U) ≃ₐ[S] Γ(Y, V),
      ∀ t : Γ(X, U), e ((1 : S) ⊗ₜ[R] t) = φ.appLE U V hV.le t := by
  subst V
  intro algR algS
  let V := φ ⁻¹ᵁ U
  let h := φ.appLE U V le_rfl
  let : Algebra Γ(X, U) Γ(Y, V) := h.hom.toAlgebra
  let hAlg : Algebra R Γ(Y, V) := ((algebraMap S Γ(Y, V)).comp (algebraMap R S)).toAlgebra
  let hTower : IsScalarTower R S Γ(Y, V) := IsScalarTower.of_algebraMap_eq' rfl
  let hTower' : IsScalarTower R Γ(X, U) Γ(Y, V) := IsScalarTower.of_algebraMap_eq fun r =>
    (affineChartPullback_scalar c d φ hφ.w U V le_rfl r).symm
  obtain ⟨hAff, hPush⟩ :=
    Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback c d φ hφ U hU
  let : Algebra.IsPushout R S Γ(X, U) Γ(Y, V) := @hPush hAlg hTower hTower'
  let e := Algebra.IsPushout.equiv R S Γ(X, U) Γ(Y, V)
  refine ⟨hAff, e, fun t => ?_⟩
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  rfl

/-- Affine chart sections along a flat finite-type map to an affine base
are a flat, finite-type algebra for the literal coefficient ring. -/
theorem affineChartSections_flat_finiteType
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
    [Flat c] [LocallyOfFiniteType c] (U : X.Opens) (hU : IsAffineOpen U) :
    let : Algebra R Γ(X, U) := algebraOfHom c U
    Module.Flat R Γ(X, U) ∧ Algebra.FiniteType R Γ(X, U) := by
  intro algR
  have hΓ : (Scheme.ΓSpecIso (.of R)).inv.hom.Flat := by
    exact RingHom.Flat.of_bijective
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.bijective
  have hApp : (c.appLE ⊤ U le_top).hom.Flat := c.flat_appLE (isAffineOpen_top _) hU le_top
  change (algebraMap R Γ(X, U)).Flat ∧ _
  exact ⟨hΓ.comp hApp,
    SchemeTheory.LocalGeometry.SmoothnessDefect.finiteType_sectionsAlgebra c U hU⟩

end AlgebraicGeometry
