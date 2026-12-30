/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackLineBundlePullbackIso

/-! # Pulling back both modules of a relative point -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

open RelPicard

open NeronModelInfra

theorem nonempty_pullback_ofPoint_lineBundle_iso_and_idealModule_iso_of_range_subset
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (u : SchemeHomOver t c) (hu : Set.range u.val.base ⊆ (U : Set C)) (ψ : SchemeHomOver t' t)
    (hψu : (ψ.val ≫ u.val) ≫ c = t') :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (RelEffCartierDiv.ofPoint c u.val
      u.property).lineBundle ≅
        (RelEffCartierDiv.ofPoint c (ψ.val ≫ u.val) hψu).lineBundle) ∧
      Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (RelEffCartierDiv.ofPoint c u.val
        u.property).idealModule ≅
        (RelEffCartierDiv.ofPoint c (ψ.val ≫ u.val) hψu).idealModule) := by
  rw [← pullbackAlong_ofPoint c u.val u.property ψ.val ψ.property]
  have inside := supportedIn_ofPoint u.val u.property U (fun y => hu ⟨y, rfl⟩)
  refine ⟨pullback_lineBundle_supported c U ψ _ inside, ?_⟩
  have comparison := Scheme.IdealSheafData.IsInvertible.isIso_pullbackModuleComparison
    (baseChangeSnd c ψ) (isInvertible_I_of_supportedIn U _ inside)
    (isInvertible_I_of_supportedIn U _ (inside.pullbackAlong ψ.val ψ.property))
  exact ⟨@asIso _ _ _ _ _ comparison⟩

end AlgebraicGeometry.RelEffCartierDiv
