/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.IsLFPInjRelPicardPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf

/-! Injectivity for Picard zero over a filtered colimit. -/

public section

universe u v

open CategoryTheory Opposite AlgebraicGeometry NeronModelInfra AlgebraicGeometry.AffineLimit

namespace AlgebraicGeometry

/-- Detection at a finite stage passes to any subfunctor, with the very same stage. -/
theorem AffineLimit.IsLFPInj.subfunctor {R : Type u} [CommRing R]
    {G : (Over (Spec (.of R)))ᵒᵖ ⥤ Type v} (detected : AffineLimit.IsLFPInj G)
    (S : Subfunctor G) : AffineLimit.IsLFPInj S.toFunctor := by
  intro A _ _ B fg x y eq
  obtain ⟨C, finite, le, same⟩ := detected A B fg x.val y.val (congrArg Subtype.val eq)
  exact ⟨C, finite, le, Subtype.ext same⟩

namespace RelPicard

theorem isLFPInj_of_twoCharts {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 _) c}
    (V : C.TwoAffineOpenCover) (P : SubPicCondition c ε) :
    IsLFPInj (relSubPicPresheaf c ε P) :=
  (isLFPInj_relPicardPresheaf R V c ε).subfunctor P.family

theorem isLFPInj_relSubPicPresheaf_algEquivZeroCut
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec
      (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m) :
    IsLFPInj (relSubPicPresheaf c ε (algEquivZeroCut c ε)) := by
  exact isLFPInj_of_twoCharts (h𝔉 0).choose.twoAffineOpenCover (algEquivZeroCut c ε)

end RelPicard

end AlgebraicGeometry
