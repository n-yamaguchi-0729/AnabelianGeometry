/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.FiniteEtaleHasChartSections
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurvePolynomialIsUnitAevalImpEtaleLevelSet
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field
public import StacksFrontier.RingTheory.Flat.ReducedFibres
public import StacksFrontier.RingTheory.Smooth.Reduced

/-! # Finite étale chart sections over a field -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard

theorem exists_finite_etale_hasChartSections_of_field
    (F : Type u) [Field F]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of F)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of F))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m ∧ IsUnit (𝔉.m : F)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra F R') (_ : Module.Finite F R')
      (_ : Algebra.Etale F R') (_ : Module.FaithfullyFlat F R') (_ : IsNoetherianRing R') (_ :
        _root_.IsReduced R')
      (n g r : ℕ) (_ : 2 * g < r)
      (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R'))) (baseChange F c R')),
      HasChartSections (baseChange F c R') γ := by
  have charts := exists_finite_etale_hasChartSections_of_finiteMapData F c ε
    (fun m => (h𝔉 m).imp fun D w => ⟨w.1,
      exists_polynomial_isUnit_aeval_imp_etale_levelSet F c ε D.U D.isAffineOpen_U
        D.mem_U_iff D.f D.m w.2 D.levelSet_free⟩)
  obtain ⟨A, ring, algebra, fin, et, flat, noeth, data⟩ := charts
  exact ⟨A, ring, algebra, fin, et, flat, noeth,
    Algebra.isReduced_of_smooth F A, data⟩

end AlgebraicGeometry.RelPicard
