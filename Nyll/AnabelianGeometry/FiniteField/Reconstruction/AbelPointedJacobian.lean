/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaIndependent
public import Nyll.JacobianVarieties.Picard.CurveModelSmoothOfRelativeDimensionGenusFF
public import Nyll.JacobianVarieties.Picard.GenusDimension
public import Nyll.JacobianVarieties.Picard.Pic0SchemePoints

/-! # A pointed Jacobian with compatible point and tangent coordinates -/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.RelPicard CategoryTheory
open NeronModelInfra GoodReductionJacobian JacobianVarieties.Picard

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- The same representing object and Abel map work on ordinary and on
dual-number points. Both are obtained from the diagonal twist on local tests. -/
theorem exists_pointed_abel_data (M : CurveModel K F) (p : Place K F)
    {W : Divisor K F} (hw : IsCanonicalClass W) (n m : ℕ) :
    ∃ (J : Scheme.{u}) (j : J ⟶ Spec (.of K)),
      IsProper j ∧ IsIntegral J ∧ SmoothOfRelativeDimension (genusFF K F) j ∧
      ∃ (G : RelativeGroupLaw K j) (hc : G.IsCommutative)
        (aj : SchemeHomOver M.toBase j) (a : Pic0 K F ≃+ G.AlgPoints hc K),
        (∀ x : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
          (RelativeGroupLaw.AlgPoints.toPoint (a (Pic0.placeDifference p
            (IsCurveOver.deg_eq_one_of_isAlgClosed p) (M.pointEquivPlace x)))).val =
            x.val ≫ aj.val) ∧
        ∀ x : Columns (genusFF K F) n → SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
          AbelTangentIndependent G hc aj (coefficients (genusFF K F) n m) x ↔
            AbelIndependent m W (fun i => M.pointEquivPlace (x i)) := by
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  let ε := M.pointEquivPlace.symm p
  obtain ⟨D, ⟨hD⟩, hs, hp, hi⟩ := exists_representsRelSubPic_of_field_with_genus K M.toBase ε
  have : GeometricallyConnected D.toBase := by
    rw [GeometricallyConnected.eq_geometrically]
    intro L _ y T fst snd h
    have : IsIntegral T := (geometricallyIntegral_iff D.toBase).mp hi y fst snd h
    exact inferInstanceAs (ConnectedSpace T)
  have : Smooth D.toBase :=
    SmoothOfRelativeDimension.smooth (SmoothProperCurve.geometricGenus K M.toBase) D.toBase
  obtain ⟨z, hz, hfd, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have hd := CurveModel.smoothOfRelativeDimension_genusFF_of_representsRelSubPic
    K F ⟨z, hz, hfd⟩ M ε D hD
  let G := hD.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase ε)
  have hc : G.IsCommutative :=
    hD.relativeGroupLaw_isCommutative (P := algEquivZeroGroupCut M.toBase ε)
  obtain ⟨aj, _, hclass⟩ := exists_abelJacobi_local K M.toBase ε D hD
  obtain ⟨a, ha, _⟩ := exists_pic0_addEquiv_algPoints_of_abelJacobi M ε D hD aj
    (fun L _ t x => hclass L t x)
  refine ⟨D.P, D.toBase, hp, GeometricallyIntegral.isIntegral_of_subsingleton D.toBase,
    hd, G, hc, aj, a, ?_, ?_⟩
  · intro x
    obtain ⟨E, he, hx⟩ := ha x
    have hε : M.pointEquivPlace ε = p := M.pointEquivPlace.apply_symm_apply p
    rw [hε] at he
    rw [placeDifference_eq_mk p (M.pointEquivPlace x) E he]
    exact hx
  · intro x
    have haj : AbelDualClass hD aj := fun y => hclass (DualNumber K) _ y
    simpa only [Equiv.symm_apply_apply] using
      abelTangentIndependent_coefficients_iff M ε D hD hc aj haj hw m
        (fun i => M.pointEquivPlace (x i))

end AlgebraicCurve.Divisor.ThetaCycle
