/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTangentEquivalence
public import Nyll.SchemeTheory.Morphisms.PointFibreDominant
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreMaximal

/-! # Coordinates on the fibre of a morphism -/

@[expose] public noncomputable section

open CategoryTheory NeronModelInfra

namespace AlgebraicGeometry.PointFibre

open Scheme.TwoAffineOpenCover RelPicard

universe u

variable {X Y : Scheme.{u}} {K : Type u} [Field K]
  (s : X ⟶ Spec (.of K)) {t : Y ⟶ Spec (.of K)}
  (f : X ⟶ Y) (y : SchemeHomOver (𝟙 (Spec (.of K))) t)
  {U : Y.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen (f ⁻¹ᵁ U))
  (hy : ⊤ ≤ y.val ⁻¹ᵁ U)

local notation "π" => affineMarkedSectionEvaluation t y.val y.property U hy

include hu hv in
/-- The equations on an affine fibre over a point, evaluated in any test algebra. -/
theorem coordinate_condition {D : Type u} [CommRing D] [Algebra K D] :
    let := algebraOfHom t U
    let := algebraOfHom s (f ⁻¹ᵁ U)
    let := (f.app U).hom.toAlgebra
    ∀ z : Γ(X, f ⁻¹ᵁ U) →ₐ[K] D,
      (∀ a, z (algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U) a) = algebraMap K D (π a)) ↔
      (SquareZero.spectrumMap z ≫ hv.fromSpec) ≫ f = specMap K D ≫ y.val := by
  intro alg₁ alg₂ alg₃ z
  have he : SquareZero.spectrumMap π ≫ hu.fromSpec = y.val :=
    hu.fromSpec_coordinates _ _
  have h : (∀ a, z (algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U) a) = algebraMap K D (π a)) ↔
      f.app U ≫ CommRingCat.ofHom z.toRingHom =
        CommRingCat.ofHom (π).toRingHom ≫ CommRingCat.ofHom (algebraMap K D) :=
    ⟨fun h => CommRingCat.hom_ext (RingHom.ext h), fun e a => ConcreteCategory.congr_hom e a⟩
  rw [h, ← Spec.map_injective.eq_iff, ← cancel_mono hu.fromSpec, Spec.map_comp,
    Spec.map_comp, Category.assoc, Category.assoc, chart_square f hu hv, ← Category.assoc]
  exact iff_of_eq (congrArg (fun a =>
    (SquareZero.spectrumMap z ≫ hv.fromSpec) ≫ f = specMap K D ≫ a) he)

include hy in
theorem point_inside (x : Points s f y) : ⊤ ≤ x.val.val ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, x.property]
  exact hy

/-- Read a rational point in the affine coordinate ring, retaining its fibre equations. -/
def chart_coordinates (x : Points s f y) :
    let := algebraOfHom t U
    let := algebraOfHom s (f ⁻¹ᵁ U)
    let := (f.app U).hom.toAlgebra
    Algebra.FiniteFibre.Points Γ(X, f ⁻¹ᵁ U) π K := by
  intro alg₁ alg₂ alg₃
  let hx := point_inside s f y hy x
  let z := affineMarkedSectionEvaluation s x.val.val x.val.property (f ⁻¹ᵁ U) hx
  have he : SquareZero.spectrumMap z ≫ hv.fromSpec = x.val.val :=
    hv.fromSpec_coordinates _ _
  refine ⟨z, (coordinate_condition s f y hu hv hy z).mpr ?_⟩
  have hi : specMap K K = 𝟙 _ := Spec.map_id _
  rw [he, x.property, hi, Category.id_comp]

end AlgebraicGeometry.PointFibre
