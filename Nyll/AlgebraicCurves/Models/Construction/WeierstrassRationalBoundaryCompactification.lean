/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassCompactificationBoundary
public import Nyll.AlgebraicCurves.Models.Sections.RationalPlaceSection

/-! # The smooth proper compactification with its rational section at infinity -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WeierstrassCurve

universe u

variable {k : Type u} [Field k] [CharZero k]

/-- The affine chart of the smooth Weierstrass equation omits the single
rational point at infinity in a geometrically integral smooth proper model.
The model uses the original Weierstrass fraction field. -/
theorem exists_affineScheme_smoothProper_rationalBoundary (W : WeierstrassCurve k)
    [W.IsElliptic] (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    ∃ (M : CurveModel k W.toAffine.FunctionField) (j : W.affineScheme ⟶ M.C)
      (σ : Spec (.of k) ⟶ M.C),
      IsOpenImmersion j ∧ j ≫ M.toBase = W.affineSchemeToBase ∧
      IsClosedImmersion σ ∧ σ ≫ M.toBase = 𝟙 _ ∧
      (Set.range j)ᶜ = Set.range σ ∧ GeometricallyIntegral M.toBase ∧
      Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
        M.C.fromSpecStalk (genericPoint M.C) =
      Spec.map (CommRingCat.ofHom
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)) ≫ j := by
  let f := W.affineSchemeToBase
  let _ : Algebra k W.affineScheme.functionField := (baseToFunctionField f).toAlgebra
  let _ : SmoothOfRelativeDimension 1 f :=
    W.smoothOfRelativeDimension_affineSchemeToBase (by norm_num) h₁ h₃
  obtain ⟨P, j, hj, hbase, _⟩ := exists_curveModel_openImmersion_of_smooth_curve k f
  let _ : IsOpenImmersion j := hj
  let _ : AlgebraicGeometry.IsIntegral P.C := P.isIntegral
  let _ : IsProper P.toBase := P.isProper
  let _ : SmoothOfRelativeDimension 1 P.toBase := P.smooth
  let M := W.affineCompactificationModel P.toBase j hbase
  obtain ⟨x, hx, hrange⟩ := W.exists_affineCompactification_complement_singleton P.toBase j
    hbase h₁ h₃
  let xM : closedPoints M.C := x
  let jM : W.affineScheme ⟶ M.C := j
  let _ : IsOpenImmersion jM := hj
  have hjM : jM ≫ M.toBase = f := hbase
  have hxM : (M.placeOfPoint xM).IsRational := hx
  obtain ⟨σ, hσ, hσbase, hσrange⟩ := M.exists_closedSection_of_isRational_placeOfPoint xM hxM
  let hcurve : IsCurveOver k W.toAffine.FunctionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
      M.toBase M.ffEquiv M.ffEquiv_algebraMap
  let _ : HasPrincipalDivisors k W.toAffine.FunctionField := hcurve.toHasPrincipalDivisors
  have hdeg : (M.placeOfPoint xM).deg ≠ 0 :=
    (Place.deg_eq_one_of_isRational hxM).symm ▸ one_ne_zero
  have hconst := constantsAreBase_of_exists_isRational (M.placeOfPoint xM) hxM hdeg
  exact ⟨M, jM, σ, inferInstance, hjM, hσ, hσbase, hrange.trans hσrange.symm,
    M.geometricallyIntegral_of_constantsAreBase hconst,
    W.affineCompactificationModel_generic P.toBase j hbase⟩

end WeierstrassCurve
