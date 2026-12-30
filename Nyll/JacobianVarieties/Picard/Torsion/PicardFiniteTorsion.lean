/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.Torsion.Degree
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.AbelJacobiPicardRepresentability
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Existence
public import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField
public import Nyll.JacobianVarieties.Picard.Torsion.TorsionAlgebraicPoints
public import Nyll.SchemeTheory.LocalGeometry.RationalSectionFieldPoints
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed

/-! # Finite torsion in the divisor model of the compact Jacobian -/

public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.RelPicard
open NeronModelInfra GoodReductionJacobian

namespace AlgebraicCurve.Pic0

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [Algebra.EssFiniteType K F] [IsCurveOver K F]

/-- The actual geometric points killed by a nonzero integer form a finite
group. The characteristic may divide the integer, since only finiteness
of the multiplication kernel as a scheme is used. -/
theorem finite_torsion_of_isAlgClosed (n : ℕ) (hn : n ≠ 0) :
    Finite (torsion K F n) := by
  obtain ⟨x, hx, hfin, -⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨M⟩ := CurveModel.nonempty_of_perfectField K F ⟨x, hx, hfin⟩
  have : IsProper M.toBase := M.isProper
  have : SmoothOfRelativeDimension 1 M.toBase := M.smooth
  have : IsIntegral M.C := M.isIntegral
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  obtain ⟨s, hs⟩ := exists_rationalSection_of_nonempty M.toBase
  let ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase := ⟨s, hs⟩
  obtain ⟨D, ⟨hD⟩, hsD, hpD, hgD⟩ := exists_representsRelSubPic_of_field K M.toBase ε
  have : Smooth D.toBase := hsD
  have : IsProper D.toBase := hpD
  have : GeometricallyConnected D.toBase := hgD
  let G := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase ε) hD
  let hc : G.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative
    (P := algEquivZeroGroupCut M.toBase ε) hD
  have hA : AbelianSchemePropertyBundle K D.toBase :=
    { smooth := hsD
      proper := hpD
      connectedFibres := fun v => D.toBase.isConnected_preimage_singleton v
      hasGroupLaw := ⟨G⟩ }
  obtain ⟨aj, _, hclass⟩ := exists_abelJacobi_of_representsRelSubPic K M.toBase ε D hD
  obtain ⟨e, -, -⟩ := JacobianVarieties.Picard.exists_pic0_addEquiv_algPoints_of_abelJacobi
    M ε D hD aj hclass
  have : Finite (Submodule.torsionBy ℤ (G.AlgPoints hc K) (n : ℤ)) :=
    G.finite_torsionBy_algPoints hc hA K n hn
  let j : torsion K F n → Submodule.torsionBy ℤ (G.AlgPoints hc K) (n : ℤ) :=
    fun t => ⟨e t.val, by
      change (n : ℤ) • e t.val = 0
      rw [← map_zsmul, mem_torsion.mp t.property, map_zero]⟩
  apply Finite.of_injective j
  exact fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))

end AlgebraicCurve.Pic0
