/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDualSum
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIdentityCover
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelVelocityCover
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelChartParameter
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelChartRelations

/-! # From dual-number Abel identities to the existence of a rational function -/

public section

open AlgebraicGeometry AlgebraicGeometry.RelPicard CategoryTheory
open NeronModelInfra GoodReductionJacobian
open AlgebraicCurve AlgebraicCurve.LSpace AlgebraicCurve.Divisor
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace JacobianVarieties.Picard

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  (M : CurveModel K F)
  (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase) (D : RelativePic0Designation K M.toBase)
  (hD : RepresentsRelSubPic M.toBase ε (algEquivZeroCut M.toBase ε) D)
  (hc : (hD.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase ε)).IsCommutative)
  (aj : SchemeHomOver M.toBase D.toBase)

local notation "G" => hD.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase ε)

/-- One system of velocities identifies all integer relations with solvability
of the corresponding principal-parts problem. -/
theorem exists_abel_tangent_parts (haj : AbelDualClass hD aj)
    {I : Type*} [Fintype I] (P : I → Place K F) :
    let x := fun i => M.pointEquivPlace.symm (P i)
    ∃ e : ∀ i, TangentPoints M.toBase (x i).val K ≃ K,
      (∀ i, e i (tangentConstant (x i)) = 0) ∧
      ∀ (n : I → ℤ) (v : ∀ i, TangentPoints M.toBase (x i).val K),
        let u := ∑ i, Finsupp.single (P i) (n i • e i (v i))
        (∑ i, n i • abelTangentPoint G hc aj (v i)) =
          ∑ i, n i • abelTangentPoint G hc aj (tangentConstant (x i)) ↔
        ∃ r : F, ∀ R : Place K F,
          r - algebraMap K F (u R) / R.uniformizer ∈ R.toValuationSubring := by
  intro x
  obtain ⟨V, t, hV0, hV1, hV01, ht⟩ := M.exists_velocity_cover P
  have step (i : I) :=
    M.exists_parameter_transition V (P i) (ht i).1 (ht i).2.1 (t i) (ht i).2.2.1
      (ht i).2.2.2.1 (ht i).2.2.2.2.1 (ht i).2.2.2.2.2
  choose e he h using step
  refine ⟨e, he, fun n v => ?_⟩
  choose z r hr hs hz using fun i => h i (v i)
  let j := HomOver.baseChange V M.toBase K
  have eq : ∑ i, n i • j.map01 (z i) = j.map01 (∑ i, n i • z i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).symm
  refine (abel_sum_iff_cech hD hc aj haj V x v n (fun i => j.map01 (z i))
    (fun i => ⟨r i, hr i, hs i⟩)).trans ?_
  rw [eq, identity_cover_boundary_iff]
  exact M.chart_sum_iff_parts V P (fun i => e i (v i)) z n (fun i => (ht i).1) hz

end JacobianVarieties.Picard
