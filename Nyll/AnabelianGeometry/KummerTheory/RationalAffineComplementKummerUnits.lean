/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Rational.RationalConfigurationArithmeticPairFunction
public import Nyll.AlgebraicCurves.Models.Rational.RationalConfigurationFiniteExtensionValues
public import Nyll.AnabelianGeometry.KummerTheory.NormalizedAffineComplementKummerUnit

/-! # The same affine-complement unit on both original rational charts -/

@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra Polynomial.algebra

open AlgebraicCurve AlgebraicCurve.RationalFunctionField
open AlgebraicGeometry AlgebraicGeometry.ProjSpace
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]
  (s : Finset (Projectivization k (k × k)))

private theorem geometricPlace_eq_placeOfPoint (a : s) (ha : a.val.rep.2 ≠ 0) :
    (rationalConfigurationBoundaryPlace k κ s a).val =
      placeOfPoint κ (algebraMap k κ (a.val.rep.1 / a.val.rep.2)) := by
  let v := extendedPunctureCoordinates k κ a.val
  have hv : v ≠ 0 := extendedPunctureCoordinates_ne_zero k κ a.val
  have hv₂ : v.2 ≠ 0 := (map_ne_zero (algebraMap k κ)).mpr ha
  change literalRationalPuncturePlace κ v hv = _
  rw [literalRationalPuncturePlace_eq_placeOfPoint κ v hv hv₂]
  exact congrArg (placeOfPoint κ) (map_div₀ (algebraMap k κ) _ _).symm

private theorem geometricPlace_eq_placeInfty (i : s) (hi : i.val.rep.2 = 0) :
    (rationalConfigurationBoundaryPlace k κ s i).val = placeInfty κ := by
  let v := extendedPunctureCoordinates k κ i.val
  have hv : v ≠ 0 := extendedPunctureCoordinates_ne_zero k κ i.val
  have hv₂ : v.2 = 0 := (congrArg (algebraMap k κ) hi).trans (map_zero _)
  change literalRationalPuncturePlace κ v hv = _
  exact literalRationalPuncturePlace_eq_placeInfty κ v hv hv₂

/-- The actual arithmetic and geometric open Kummer units are the same
normalized function and retain the exact orders at their named cusps. -/
theorem rationalConfiguration_affineComplementKummerUnits
    [Algebra.IsAlgebraic k κ] [Algebra.IsSeparable k κ]
    (a i : s) (b : kˣ) (ha : a.val.rep.2 ≠ 0)
    (hb : a.val.rep.1 / a.val.rep.2 = (b : k)) (hi : i.val.rep.2 = 0) (n : ℕ+) :
    ∃ (u : Pic0.openKummerUnits k (RatFunc k)
          ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
      (w : Pic0.openKummerUnits κ (RatFunc κ)
          ((projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ s)) n),
      (u.val : RatFunc k) = affineComplementCoordinate b ∧
      (w.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k) ∧
      ∀ P : Place κ (RatFunc κ),
        P.ord (w.val : RatFunc κ) =
          (if P = (rationalConfigurationBoundaryPlace k κ s a).val then 1 else 0) -
          (if P = (rationalConfigurationBoundaryPlace k κ s i).val then 1 else 0) := by
  let M := projectiveLineRatFuncModel k
  let Mg := projectiveLineRatFuncModel κ
  let S := M.openBoundaryPlaces (rationalConfigurationOpen s).ι
  let Sg := Mg.openBoundaryPlaces (rationalConfigurationBaseChangeChart k κ s)
  let bg := Units.map (algebraMap k κ).toMonoidHom b
  have hb₀ : placeOfPoint k (b : k) ∈ S := by
    apply rationalConfigurationBoundaryPlace_rationalPlace_mem_openBoundaryPlaces k κ s a
    intro z
    rw [rationalConfigurationBoundaryPlace_coefficient_orders k κ s a z,
      literalRationalPuncturePlace_eq_placeOfPoint k a.val.rep a.val.rep_ne_zero ha, hb]
  have hi₀ : placeInfty k ∈ S := by
    apply rationalConfigurationBoundaryPlace_rationalPlace_mem_openBoundaryPlaces k κ s i
    intro z
    rw [rationalConfigurationBoundaryPlace_coefficient_orders k κ s i z,
      literalRationalPuncturePlace_eq_placeInfty k i.val.rep i.val.rep_ne_zero hi]
  have hbg : (rationalConfigurationBoundaryPlace k κ s a).val = placeOfPoint κ (bg : κ) := by
    exact (geometricPlace_eq_placeOfPoint k κ s a ha).trans
      (congrArg (placeOfPoint κ) (congrArg (algebraMap k κ) hb))
  have hig : (rationalConfigurationBoundaryPlace k κ s i).val = placeInfty κ :=
    geometricPlace_eq_placeInfty k κ s i hi
  have hbg₀ : placeOfPoint κ (bg : κ) ∈ Sg := hbg ▸
    (rationalConfigurationBoundaryPlace k κ s a).property
  have hig₀ : placeInfty κ ∈ Sg := hig ▸
    (rationalConfigurationBoundaryPlace k κ s i).property
  refine ⟨normalizedAffineComplementKummerUnit n S b hb₀ hi₀,
    normalizedAffineComplementKummerUnit n Sg bg hbg₀ hig₀, rfl,
    (affineComplementCoordinate_constantExtension b).symm, ?_⟩
  intro P
  change P.ord (affineComplementCoordinate bg) = _
  rw [affineComplementCoordinate_ord, hbg, hig]

end AnabelianGeometry.KummerTheory
