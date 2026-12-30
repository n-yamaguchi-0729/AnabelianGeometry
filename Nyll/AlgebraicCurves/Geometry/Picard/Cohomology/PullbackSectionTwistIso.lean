/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackOfPoint
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.SectionIdeal
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison

/-! # Comparison of the ideal of a marked section and its dual -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

theorem sectionIdeal_line {R : Type u} [CommRing R] {C T : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 _) c) (t : T ⟶ Spec (.of R)) :
    (sectionIdeal c ε t).IsInvertible :=
  Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := pullback.snd c t)
    (rigSection c t ε) (pullback.lift_snd _ _ _)

/-- A single comparison of line bundles gives the comparison for functions
vanishing at the mark and for functions with poles there. -/
theorem sectionPowerComparisonOfInvertible {R : Type u} [CommRing R] {C T Y : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) [IsSeparated c]
    (ε : SchemeHomOver (𝟙 _) c) (t : T ⟶ Spec (.of R)) (u : Y ⟶ pullback c t)
    (sourceLine : (sectionIdeal c ε t).IsInvertible)
    {J : Y.IdealSheafData} (line : J.IsInvertible) (eq : (sectionIdeal c ε t).comap u = J)
    (r : ℕ) :
    Nonempty ((Scheme.Modules.pullback u).obj (sectionIdeal c ε t ^ r).module ≅
      (J ^ r).module) ∧
    Nonempty ((Scheme.Modules.pullback u).obj (sectionTwist c ε t r) ≅
      (J ^ r).invModule) := by
  subst J
  have pulled := line.pow r
  rw [← Stacks.IdealSheaf.comap_pow] at pulled ⊢
  have source := sourceLine.pow r
  have cmp := Scheme.IdealSheafData.IsInvertible.isIso_pullbackModuleComparison u source pulled
  exact ⟨⟨@asIso _ _ _ _ _ cmp⟩,
    source.pullback_inverse_of_comparison u⟩

theorem sectionPowerComparison {R : Type u} [CommRing R] {C T Y : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 _) c) (t : T ⟶ Spec (.of R)) (u : Y ⟶ pullback c t)
    {J : Y.IdealSheafData} (line : J.IsInvertible) (eq : (sectionIdeal c ε t).comap u = J)
    (r : ℕ) :
    Nonempty ((Scheme.Modules.pullback u).obj (sectionIdeal c ε t ^ r).module ≅
      (J ^ r).module) ∧
    Nonempty ((Scheme.Modules.pullback u).obj (sectionTwist c ε t r) ≅
      (J ^ r).invModule) :=
  sectionPowerComparisonOfInvertible c ε t u (sectionIdeal_line c ε t) line eq r

theorem nonempty_pullback_sectionTwist_iso
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) (r : ℕ) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (sectionTwist c ε t r) ≅
      sectionTwist c ε t' r) := by
  exact (sectionPowerComparison c ε t (baseChangeSnd c ψ)
    (sectionIdeal_line c ε t') (sectionIdeal_comap c ε ψ) r).2

end AlgebraicGeometry.RelPicard
