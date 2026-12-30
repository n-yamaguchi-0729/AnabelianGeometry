/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFibrePoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFiniteFibre

/-! # Transversality, trivial tangent kernels and admissibility -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.PointFibre NeronModelInfra

namespace AlgebraicCurve.Divisor.ThetaCycle.AbelSchemePresentation

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F]
  {n m : ℕ} {p : Place K F} {W : Divisor K F} (P : AbelSchemePresentation n m p W)
  {A : Fin 3 → Divisor K F} {C : Cells n → Divisor K F}

/-- Vanishing of all tangent kernels on one fiber. -/
def TrivialKernels (y : SchemeHomOver (𝟙 (Spec (.of K))) P.t) : Prop :=
  ∀ x : Points P.s P.f y, ∀ v : TangentPoints P.s x.val.val K,
    v.val ≫ P.f = SquareZero.toBase K K ≫ (x.val.val ≫ P.f) →
    v.val = SquareZero.toBase K K ≫ x.val.val

variable [Algebra.EssFiniteType K F]

/-- Geometric transversality is detected by the linear test on the support. -/
theorem transverse_iff (hm : (m : K) = 0) (hw : IsCanonicalClass W)
    (hs : (support m A C).Nonempty) :
    TransverseFiber m W A C ↔ P.TrivialKernels (P.output A C) := by
  rw [transverseFiber_iff_abelFiber hm hw p hs]
  constructor
  · intro h x
    exact (P.tangent x.val).mpr (h (P.fiberEquiv A C x))
  · intro h u
    obtain ⟨x, rfl⟩ := (P.fiberEquiv A C).surjective u
    exact (P.tangent x.val).mp (h x)

/-- Transverse fibers of the Abel map are finite. -/
theorem finite_of_transverse (hm : (m : K) = 0) (hw : IsCanonicalClass W)
    (h : TransverseFiber m W A C) :
    Finite (Points P.s P.f (P.output A C)) :=
  finite_of_trivial_fibre_tangents P.s P.f P.hf (P.output A C)
    ((P.transverse_iff hm hw h.1).mp h)

include P in
/-- Thus there is no separate finiteness requirement for admissibility. -/
theorem admissible_of_transverse (hm : (m : K) = 0) (hw : IsCanonicalClass W)
    (h : TransverseFiber m W A C) : Admissible m A C :=
  h.admissible (P.finite_support h.1 (P.finite_of_transverse hm hw h))

end AlgebraicCurve.Divisor.ThetaCycle.AbelSchemePresentation
