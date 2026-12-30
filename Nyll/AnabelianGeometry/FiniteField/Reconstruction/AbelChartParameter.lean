/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelAffineParameter
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelVelocityTransition
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelRatioPrincipalPart

/-! # Reading the Abel class on a model from a normalized local parameter -/

public section

open AlgebraicGeometry CategoryTheory NeronModelInfra
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)
  (V : M.C.TwoAffineOpenCover)

local notation "A" => V.cover M.toBase

open AlgebraicGeometry.RelPicard

variable [IsAlgClosed K] [Nonempty V.U1] [Nonempty (V.U0 ⊓ V.U1 : M.C.Opens)]

/-- A single normalized parameter yields one tangent coordinate and representatives
of the Abel class for every choice of velocity. -/
theorem exists_parameter_transition (P : Place K F)
    (h0 : (M.placeEquiv.symm P).val ∉ V.U0) (h1 : (M.placeEquiv.symm P).val ∈ V.U1)
    (f : F) (hn : f ≠ 0) (ho : P.ord f = 1) (hu : P.HasValue (P.uniformizer / f) 1)
    (hr : ∀ R, (M.placeEquiv.symm R).val ∈ V.U1 → R ≠ P → R.ord f = 0) :
    let x := M.pointEquivPlace.symm P
    ∃ e : TangentPoints M.toBase x.val K ≃ K, e (tangentConstant x) = 0 ∧
      ∀ v, ∃ (z : (A).A01) (r : (deformationCharts (DualNumber K) V M.toBase).A01),
        GraphTransition V v r ∧
        GraphTransition V (tangentConstant x) (oneAddEpsMul K V M.toBase
          ((HomOver.baseChange V M.toBase K).map01 z) * r) ∧
        ∀ R, (M.placeEquiv.symm R).val ∈ V.U1 →
          M.chartRead (V.U0 ⊓ V.U1) z -
            algebraMap K F (Finsupp.single P (e v) R) / R.uniformizer ∈ R.toValuationSubring := by
  intro x
  have hx0 : x.val ⁻¹ᵁ V.U0 = ⊥ := by
    apply bot_unique
    intro z hz
    rw [Scheme.Hom.mem_preimage, M.placePoint_apply] at hz
    exact False.elim (h0 hz)
  have hx1 : ⊤ ≤ x.val ⁻¹ᵁ V.U1 := by
    intro z _
    rw [Scheme.Hom.mem_preimage, M.placePoint_apply]
    exact h1
  obtain ⟨t, rfl⟩ := M.exists_chartRead V.U1 f (by
    intro R h
    rw [R.integral_iff_order]
    rcases eq_or_ne R P with rfl | ne
    · rw [ho]
      exact zero_le_one
    · rw [hr R h ne])
  have ht : t ≠ 0 := fun he => hn (he ▸ map_zero _)
  have : IsDomain Γ(M.C, V.U1) :=
    Function.Injective.isDomain (M.chartRead V.U1) (M.chartRead_injective V.U1)
  let := algebraOfHom M.toBase V.U1
  have hk := M.kernel_eq_span_parameter V.U1 P hx1 t hn ho hr
  obtain ⟨e, he, h⟩ := exists_velocity_transition V x hx0 hx1 t hk (parameter_not_square hk ht)
  refine ⟨e, he, fun v => ?_⟩
  obtain ⟨z, hz, hj⟩ := M.exists_overlap_quotient V P h0 t hn hu hr (e v)
  obtain ⟨r, hv, hc⟩ := h v z hz
  exact ⟨z, r, hv, hc, hj⟩

end AlgebraicCurve.CurveModel
