/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDualJacobi
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTangentParts
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPrincipalPartTuples
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPrincipalParts

/-! # The differential of the Abel map on prescribed tuples of points -/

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

/-- Tangent lines at any finite tuple of points admit coordinates in which
the differential of every integral linear combination of the Abel map is
tested by the same canonical evaluations. Repeated points and negative
multiplicities are allowed. -/
theorem exists_abel_tangent_coordinates (haj : AbelDualClass hD aj)
    {W : Divisor K F} (hw : IsCanonicalClass W)
    {I : Type*} [Fintype I] (P : I → Place K F) :
    let x := fun i => M.pointEquivPlace.symm (P i)
    ∃ e : ∀ i, TangentPoints M.toBase (x i).val K ≃ K,
      (∀ i, e i (tangentConstant (x i)) = 0) ∧
      ∀ (n : I → ℤ) (v : ∀ i, TangentPoints M.toBase (x i).val K),
        (∑ i, n i • abelTangentPoint G hc aj (v i)) =
          ∑ i, n i • abelTangentPoint G hc aj (tangentConstant (x i)) ↔
        ∀ α : LSpace W, ∑ i, (n i : K) * e i (v i) * evalAtPoint W (P i) α = 0 := by
  intro x
  obtain ⟨O⟩ := M.nonempty_place
  obtain ⟨w, hn, hs⟩ := hw.exists_principal_part_weights O
  obtain ⟨a, ha, hp⟩ := exists_abel_tangent_parts M ε D hD hc aj haj P
  let e := fun i => (a i).trans (Equiv.mulLeft₀ (w (P i)) (hn (P i)))
  refine ⟨e, fun i => ?_, fun n v => ?_⟩
  · change w (P i) * a i (tangentConstant (x i)) = 0
    rw [ha, mul_zero]
  · let u := ∑ i, Finsupp.single (P i) (n i • a i (v i))
    refine ((hp n v).trans (hs u)).trans (forall_congr' fun α => ?_)
    rw [weighted_sum_eq_linearCombination]
    unfold u
    rw [weighted_sum_single]
    apply iff_of_eq
    apply congrArg (· = (0 : K))
    refine Finset.sum_congr rfl fun i _ => ?_
    change w (P i) * (n i • a i (v i)) * evalAtPoint W (P i) α =
      (n i : K) * (w (P i) * a i (v i)) * evalAtPoint W (P i) α
    rw [zsmul_eq_mul, mul_left_comm (w (P i))]

end JacobianVarieties.Picard
