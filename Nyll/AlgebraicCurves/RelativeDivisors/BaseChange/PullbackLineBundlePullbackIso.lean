/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.EqToHom
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDivRestrict
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso

/-! # Pulling back the line bundle of a supported family -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  NeronModelInfra

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

open AlgebraicGeometry.RelPicard

theorem pullback_lineBundle_supported
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {r : ℕ} {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : SchemeHomOver t' t)
    (D : RelEffCartierDiv c r t) (hD : D.SupportedIn U) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj D.lineBundle ≅
      (D.pullbackAlong ψ.val ψ.property).lineBundle) :=
  Scheme.IdealSheafData.IsInvertible.nonempty_pullback_invModule_iso (baseChangeSnd c ψ)
    (isInvertible_I_of_supportedIn U D hD)
    (isInvertible_I_of_supportedIn U _ (hD.pullbackAlong ψ.val ψ.property))

theorem nonempty_pullback_lineBundle_pullbackAlong_iso_of_supportedIn
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {ρ : ℕ} (E : RelEffCartierDiv c ρ (𝟙 (Spec (CommRingCat.of R)))) (hEU : E.SupportedIn U)
    ⦃T T' : Scheme.{u}⦄ {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ :
      SchemeHomOver t' t) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (E.pullbackAlong t
      (Category.comp_id t)).lineBundle ≅
      (E.pullbackAlong t' (Category.comp_id t')).lineBundle) := by
  obtain ⟨φ, rfl⟩ := ψ
  have eq := E.pullbackAlong_comp t (Category.comp_id t) φ rfl
  rw [← show (E.pullbackAlong t (Category.comp_id t)).pullbackAlong φ rfl =
    E.pullbackAlong (φ ≫ t) (Category.comp_id _) from eq]
  exact pullback_lineBundle_supported c U ⟨φ, rfl⟩ _ (hEU.pullbackAlong t (Category.comp_id t))

end AlgebraicGeometry.RelEffCartierDiv
