/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Nyll.AlgebraicCurves.Geometry.Deformation.SquareZeroDeformation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelFiber
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelDifferential

/-! # Scheme presentations of the cyclic Abel map and its point fibers -/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F]

/-- Smooth proper integral models of the same dimension, together with
the Abel map on points and a test for the kernel of its differential. -/
structure AbelSchemePresentation (n m : ℕ) (p : Place K F) (W : Divisor K F) where
  /-- The source of the ordered Abel equations. -/
  X : Scheme.{u}
  /-- The target of the ordered Abel equations. -/
  Y : Scheme.{u}
  /-- The structure map of the source. -/
  s : X ⟶ Spec (.of K)
  /-- The structure map of the target. -/
  t : Y ⟶ Spec (.of K)
  /-- The morphism defined by the integral sums. -/
  f : X ⟶ Y
  /-- The morphism respects the ground field. -/
  hf : f ≫ t = s
  /-- Properness of the source. -/
  [properSource : IsProper s]
  /-- Integrality of the source. -/
  [integralSource : IsIntegral X]
  /-- Smoothness and dimension of the source. -/
  [smoothSource : SmoothOfRelativeDimension (Fintype.card (Rows n) * genusFF K F) s]
  /-- Properness of the target. -/
  [properTarget : IsProper t]
  /-- Integrality of the target. -/
  [integralTarget : IsIntegral Y]
  /-- Smoothness and dimension of the target. -/
  [smoothTarget : SmoothOfRelativeDimension (Fintype.card (Rows n) * genusFF K F) t]
  /-- An ordered tuple of places for each source point. -/
  source : SchemeHomOver (𝟙 (Spec (.of K))) s ≃ (Columns (genusFF K F) n → Place K F)
  /-- One divisor class of degree zero per row for each target point. -/
  target : SchemeHomOver (𝟙 (Spec (.of K))) t ≃ (Rows n → Pic0 K F)
  /-- Equations for rational fibers in the given coordinates. -/
  value : ∀ (x : SchemeHomOver (𝟙 (Spec (.of K))) s) (y : SchemeHomOver (𝟙 (Spec (.of K))) t),
    x.val ≫ f = y.val ↔ abelValue m p (source x) = target y
  /-- The test for the kernel of the differential in canonical coordinates. -/
  tangent : ∀ x : SchemeHomOver (𝟙 (Spec (.of K))) s, (∀ v : TangentPoints s x.val K,
    v.val ≫ f = SquareZero.toBase K K ≫ (x.val ≫ f) →
    v.val = SquareZero.toBase K K ≫ x.val) ↔ AbelIndependent m W (source x)

namespace AbelSchemePresentation

attribute [instance] properSource integralSource smoothSource
  properTarget integralTarget smoothTarget

variable {n m : ℕ} {p : Place K F} {W : Divisor K F}
  (P : AbelSchemePresentation n m p W) (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F)

/-- The point of the target specified by the divisor constraints. -/
def output : SchemeHomOver (𝟙 (Spec (.of K))) P.t :=
  P.target.symm (abelOutput p A C)

/-- All points in this fiber, including those with repeated coordinates,
match the ordered divisor formulation. -/
def fiberEquiv : {x : SchemeHomOver (𝟙 (Spec (.of K))) P.s //
    x.val ≫ P.f = (P.output A C).val} ≃ AbelFiber m p A C :=
  P.source.subtypeEquiv fun x => by
    rw [P.value, output, Equiv.apply_symm_apply]

theorem fiberEquiv_apply (x : {x : SchemeHomOver (𝟙 (Spec (.of K))) P.s //
    x.val ≫ P.f = (P.output A C).val}) :
    (P.fiberEquiv A C x).val = P.source x.val := rfl

end AbelSchemePresentation

end AlgebraicCurve.Divisor.ThetaCycle
