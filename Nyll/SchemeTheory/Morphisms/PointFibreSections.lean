/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraSmoothIsIntegrallyClosedIsDomain

/-! # Scalar towers and normality on the charts of a smooth variety -/

public section

open CategoryTheory

namespace AlgebraicGeometry.PointFibre

open Scheme.TwoAffineOpenCover

universe u

variable {X Y : Scheme.{u}} {K : Type u} [Field K]
  (s : X ⟶ Spec (CommRingCat.of K)) {t : Y ⟶ Spec (CommRingCat.of K)}
  (f : X ⟶ Y)

theorem chart_tower (hf : f ≫ t = s) (U : Y.Opens) :
    let := algebraOfHom t U
    let := algebraOfHom s (f ⁻¹ᵁ U)
    let := (f.app U).hom.toAlgebra
    IsScalarTower K Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := by
  subst s
  intro alg₁ alg₂ alg₃
  have h := f.sectionsRingMap_comp t (V := U) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  exact IsScalarTower.of_algebraMap_eq fun r => (ConcreteCategory.congr_hom h r).symm

theorem chart_smooth [Smooth s] {V : X.Opens} (hv : IsAffineOpen V) :
    let := algebraOfHom s V
    Algebra.Smooth K Γ(X, V) := by
  intro alg
  have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, V)))) := by
    rw [specMap_algebraMap_eq_fromSpec_comp s hv]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h

theorem chart_normal [IsIntegral X] [Smooth s] {V : X.Opens} (hv : IsAffineOpen V)
    [Nonempty V] : IsIntegrallyClosed Γ(X, V) := by
  let := algebraOfHom s V
  have : Algebra.Smooth K Γ(X, V) := chart_smooth s hv
  exact Algebra.Smooth.isIntegrallyClosed_of_isDomain K _

end AlgebraicGeometry.PointFibre
