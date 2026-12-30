/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFibreTangent

/-! # Full supports and transverse fibers of the geometric Abel map -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.PointFibre NeronModelInfra

namespace AlgebraicCurve.Divisor.ThetaCycle.AbelSchemePresentation

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {n m : ℕ} {p : Place K F} {W : Divisor K F} (P : AbelSchemePresentation n m p W)
  {A₀ : Fin 3 → Divisor K F} {C₀ : Cells n → Divisor K F}

/-- Transfer the geometric comparison with a single transverse fiber to the
purely divisorial condition of being full. No nonemptiness or finiteness
assumption is needed on the fiber being tested. -/
theorem full_iff_transverse_of_comparison (hm : (m : K) = 0) (hw : IsCanonicalClass W)
    (h₀ : TransverseFiber m W A₀ C₀)
    (hcomp : ∀ y : SchemeHomOver (𝟙 (Spec (.of K))) P.t,
      Nonempty (Points P.s P.f y) → Finite (Points P.s P.f y) →
      Nat.card (Points P.s P.f y) ≤ Nat.card (Points P.s P.f (P.output A₀ C₀)) ∧
      (Nat.card (Points P.s P.f y) = Nat.card (Points P.s P.f (P.output A₀ C₀)) ↔
        P.TrivialKernels y))
    (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F) :
    Full m A C ↔ TransverseFiber m W A C := by
  have ha₀ := P.admissible_of_transverse hm hw h₀
  constructor
  · intro h
    have hs : (support m A C).Nonempty := (Set.ncard_pos h.1.1).mp
      (lt_of_lt_of_le ((Set.ncard_pos ha₀.1).mpr h₀.1) (h.2 A₀ C₀ ha₀))
    obtain ⟨hle, he⟩ := hcomp _ (P.nonempty_points hs) (P.finite_points h.1 hs)
    have hge := (P.full_iff_maximal h.1 hs).mp h A₀ C₀ ha₀ h₀.1
    exact (P.transverse_iff hm hw hs).mpr (he.mp (le_antisymm hle hge))
  · intro h
    have ha := P.admissible_of_transverse hm hw h
    have he := (hcomp _ (P.nonempty_points h.1) (P.finite_points ha h.1)).2.mpr
      ((P.transverse_iff hm hw h.1).mp h)
    refine (P.full_iff_maximal ha h.1).mpr fun B D hb hs => ?_
    rw [he]
    exact (hcomp _ (P.nonempty_points hs) (P.finite_points hb hs)).1

/-- Apply the geometric point-count theorem with the chosen reference fiber.
Its hypotheses of nonemptiness, finiteness and trivial tangent kernels are
all consequences of transversality. -/
theorem full_iff_transverse_of_point_bound (hm : (m : K) = 0) (hw : IsCanonicalClass W)
    (h₀ : TransverseFiber m W A₀ C₀)
    (hbound : ∀ y₀ : SchemeHomOver (𝟙 (Spec (.of K))) P.t,
      Nonempty (Points P.s P.f y₀) → Finite (Points P.s P.f y₀) → P.TrivialKernels y₀ →
      ∀ y : SchemeHomOver (𝟙 (Spec (.of K))) P.t,
      Nonempty (Points P.s P.f y) → Finite (Points P.s P.f y) →
        Nat.card (Points P.s P.f y) ≤ Nat.card (Points P.s P.f y₀) ∧
        (Nat.card (Points P.s P.f y) = Nat.card (Points P.s P.f y₀) ↔ P.TrivialKernels y))
    (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F) :
    Full m A C ↔ TransverseFiber m W A C :=
  P.full_iff_transverse_of_comparison hm hw h₀
    (hbound _ (P.nonempty_points h₀.1) (P.finite_of_transverse hm hw h₀)
      ((P.transverse_iff hm hw h₀.1).mp h₀)) A C

end AlgebraicCurve.Divisor.ThetaCycle.AbelSchemePresentation
