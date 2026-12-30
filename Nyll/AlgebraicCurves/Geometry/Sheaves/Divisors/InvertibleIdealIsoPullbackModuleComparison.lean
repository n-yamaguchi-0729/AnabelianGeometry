/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.LocalMorphisms
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleIsoLocallySurjective
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule


/-! # Pullback comparison for invertible ideals -/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The comparison is always locally onto. Thus for an invertible source
its being an isomorphism is detected by the rank of the target alone. -/
theorem IsInvertible.comparison_iff {X Y : Scheme.{u}} {I : X.IdealSheafData}
    (hI : I.IsInvertible) (f : Y ⟶ X) :
    IsIso (Stacks.Divisors.pullbackIdealSheafComapMap f I) ↔
      Modules.IsInvertible (I.comap f).module := by
  have src := Modules.IsInvertible.pullback f hI.isInvertible_module
  constructor
  · intro iso
    apply (Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mp
    exact Modules.IsLocallyFreeOfRank.of_iso (@asIso _ _ _ _ _ iso)
      ((Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mpr src)
  · exact fun dst => Modules.IsInvertible.isIso_of_locallySurjective src dst _
      ((Modules.Hom.epi_iff_locallySurjective _).mp
        (Stacks.Divisors.epi_pullbackIdealSheafComapMap f I))

theorem IsInvertible.isIso_pullbackModuleComparison
    {X X' : Scheme.{u}} (f : X' ⟶ X) {I : X.IdealSheafData} (hI : I.IsInvertible)
    (hI' : (I.comap f).IsInvertible) : IsIso (Stacks.Divisors.pullbackIdealSheafComapMap f I) :=
  (hI.comparison_iff f).mpr hI'.isInvertible_module

end AlgebraicGeometry.Scheme.IdealSheafData
