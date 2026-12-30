/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTangentEquivalence
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGraphRatio
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIdealTransition

/-! # From one affine uniformizer to all infinitesimal Abel classes at its point -/

public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  [IsSeparated c] [SmoothOfRelativeDimension 1 c]
  (V : C.TwoAffineOpenCover)

local notation "A" => V.cover c
local notation "B" => deformationCharts K V c
local notation "D" => deformationCharts (DualNumber K) V c
local notation "s" => HomOver.baseChange V c K

variable (x : SchemeHomOver (𝟙 (Spec (.of K))) c) (h0 : x.val ⁻¹ᵁ V.U0 = ⊥)
  (h1 : ⊤ ≤ x.val ⁻¹ᵁ V.U1)

local notation "π" => tangentEvaluation x h1

include h0 in
private theorem moving_transition (t : Γ(C, V.U1)) (ht : RingHom.ker π = Ideal.span {t})
    (v : TangentPoints c x.val K) :
    GraphTransition V v ((D).ρ1 (graphGenerator (c := c) (U := V.U1) t
      ((tangentCoordinates x V.isAffineOpen_U1 h1 v).val t).snd)) :=
  graphTransition_of_span V v _
    (tangent_graph_unit v h0 (V.pullback c (DualNumber K)).isAffineOpen_U0)
    (tangent_graph_generator x V.isAffineOpen_U1 h1 v
      (V.pullback c (DualNumber K)).isAffineOpen_U1 t ht)

include h0 in
/-- One parameter gives one coordinate for all tangent vectors. Any section
realizing the quotient of that coordinate by t computes the transition ratio. -/
theorem exists_velocity_transition (t : Γ(C, V.U1)) (ht : RingHom.ker π = Ideal.span {t})
    (hn : t ∉ RingHom.ker π ^ 2) :
    ∃ e : TangentPoints c x.val K ≃ K, e (tangentConstant x) = 0 ∧
      ∀ (v : TangentPoints c x.val K) (z : (A).A01), z * (A).ρ1 t = algebraMap K (A).A01 (e v) →
        ∃ r, GraphTransition V v r ∧
          GraphTransition V (tangentConstant x) (oneAddEpsMul K V c ((s).map01 z) * r) := by
  obtain ⟨e, he, h⟩ := exists_tangentVelocity x V.isAffineOpen_U1 h1 t ht hn
  refine ⟨e, he, fun v z hz => ?_⟩
  have hv := moving_transition V x h0 h1 t ht v
  have hc := moving_transition V x h0 h1 t ht (tangentConstant x)
  erw [h] at hv
  erw [h, he, graph_generator_ratio c V t z (e v) hz] at hc
  exact ⟨_, hv, hc⟩

end AlgebraicGeometry.RelPicard
