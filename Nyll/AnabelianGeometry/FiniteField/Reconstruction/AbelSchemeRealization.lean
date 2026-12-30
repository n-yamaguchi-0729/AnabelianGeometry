/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMatrixInjective
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointedJacobian
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPowerPicard
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSchemePresentation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSmoothPower

/-! # Realizing the cyclic Abel map between smooth proper powers -/

public section

universe u

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- A geometric realization of the ordered Abel equations, with the source
and target of the same dimension and an exact tangent criterion. -/
theorem nonempty_abelSchemePresentation (M : CurveModel K F) (p : Place K F)
    {W : Divisor K F} (hw : IsCanonicalClass W) (hg : 1 ≤ genusFF K F) (n m : ℕ) :
    Nonempty (AbelSchemePresentation n m p W) := by
  obtain ⟨J, j, hp, hi, hs, G, hc, aj, a, ha, ht⟩ := exists_pointed_abel_data M p hw n m
  obtain ⟨b, _, _, hb, _⟩ := G.exists_sectionCoordinates hc a
  obtain ⟨X, hpX, hiX, hsX⟩ :=
    SchemePower.exists_smooth_proper M.toBase 1 (Columns (genusFF K F) n)
  obtain ⟨Y, hpY, hiY, hsY⟩ := SchemePower.exists_smooth_proper j (genusFF K F) (Rows n)
  have hd : Fintype.card (Columns (genusFF K F) n) * 1 =
      Fintype.card (Rows n) * genusFF K F := by
    change Fintype.card (Rows n × Fin (genusFF K F - 1 + 1)) * 1 = _
    rw [mul_one, Fintype.card_prod, Fintype.card_fin, Nat.sub_add_cancel hg]
  rw [hd] at hsX
  let k := coefficients (genusFF K F) n m
  let φ := X.abelMatrix Y G hc aj k
  refine ⟨{
    X := X.obj
    Y := Y.obj
    s := X.base
    t := Y.base
    f := φ.val
    hf := φ.property
    source := X.coordinates M.pointEquivPlace
    target := Y.coordinates b.symm
    value := ?_
    tangent := ?_ }⟩
  · intro x y
    exact X.abelMatrix_value Y M.pointEquivPlace G hc aj k a b hb
      (Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p)) ha x y
  · intro x
    exact (X.abelMatrix_injective_iff Y G hc aj k x).trans (ht (X.points _ x))

/-- Over an algebraically closed field the function field alone determines
an input model for the preceding realization. -/
theorem exists_abelSchemePresentation (p : Place K F) {W : Divisor K F}
    (hw : IsCanonicalClass W) (hg : 1 ≤ genusFF K F) (n m : ℕ) :
    Nonempty (AbelSchemePresentation n m p W) := by
  obtain ⟨z, hz, hfd, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨M⟩ := CurveModel.nonempty_of_perfectField K F ⟨z, hz, hfd⟩
  exact nonempty_abelSchemePresentation M p hw hg n m

end AlgebraicCurve.Divisor.ThetaCycle
