/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Existence

/-! # The pointed relative Picard scheme over a reduced noetherian local ring -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

universe u

/-- A section of a smooth proper geometrically integral curve over a reduced
noetherian local ring gives a smooth proper relative Picard scheme. -/
theorem exists_representsRelSubPic_of_reducedLocalRing
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) :
    ∃ D : RelativePic0Designation R c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase := by
  apply exists_representsRelSubPic_of_local_finiteMapData R c ε
  intro m₀
  obtain ⟨𝔉, hm, hu⟩ := exists_finiteMapData_le_isUnit R c ε m₀
  exact ⟨𝔉, hm, exists_polynomial_isUnit_aeval_imp_etale_levelSet R c ε
    𝔉.U 𝔉.isAffineOpen_U 𝔉.mem_U_iff 𝔉.f 𝔉.m hu 𝔉.levelSet_free⟩

end AlgebraicGeometry.RelPicard
