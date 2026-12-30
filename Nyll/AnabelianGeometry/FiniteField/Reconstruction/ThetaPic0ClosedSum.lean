/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPairParameters
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointLinearCombination
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaClosedSum
public import Nyll.JacobianVarieties.Picard.Pic0SchemePoints

/-! # Closedness of a linear translate of the Abel sum condition -/

public section

open CategoryTheory AlgebraicGeometry NeronModelInfra Filter JacobianVarieties.Picard
open AnabelianGeometry.FiniteField

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- A translate of an arbitrary integral multiple of an Abel point lies
in the degree-d Abel image everywhere if it does so infinitely often. -/
theorem pic0_sum_of_frequently (p : Place K F) (a : Pic0 K F) (m : ℤ) (d : ℕ)
    (h : ∃ᶠ P in cofinite, ∃ t : Fin d → Place K F,
      ∑ i, Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p) (t i) =
        a + m • Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p) P) :
    ∀ P, ∃ t : Fin d → Place K F,
      ∑ i, Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p) (t i) =
        a + m • Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p) P := by
  obtain ⟨M⟩ := nonempty_model_of_curve K F
  obtain ⟨J, j, _, hj, _, _, e, aj, add, neg, haj, hadd, hneg, hpoint, hAdd, hNeg, _⟩ :=
    exists_pic0_schemePoints M p
  have : IsSeparated j := hj
  let q : Place K F → SchemeHomOver (𝟙 (Spec (.of K))) M.toBase := M.pointEquivPlace.symm
  let f := Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p)
  have hf : RealizesPointMap q e f := by
    refine ⟨aj, haj, fun P => ?_⟩
    have he := hpoint (M.pointEquivPlace.symm P)
    rw [Equiv.apply_symm_apply] at he
    exact he
  let H := pointMapSubgroup q e add neg hadd hneg hAdd hNeg
  have ha : (fun _ => a) ∈ H := realizesPointMap_const q e a
  have hm : f ∈ H := hf
  have hg : (fun P => a + m • f P) ∈ H := H.add_mem ha (H.zsmul_mem hm m)
  exact point_sum_of_frequently M e f (fun P => a + m • f P) hf hg add hadd hAdd d h

end AlgebraicCurve.Divisor.ThetaCycle
