/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InvertibleIdealEulerCharSectionsOfTensorInvModuleEq
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI

/-! # Euler characteristic and the degree of a Cartier divisor -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace AlgebraicGeometry

namespace Scheme.TwoAffineOpenCover

variable {k : Type u} [Field k] {Y : Scheme.{u}} (y : Y ⟶ Spec (.of k))
  (V : Y.TwoAffineOpenCover)

/-- Twisting by any realization of the inverse ideal has the same effect on Euler numbers. -/
theorem eulerNumber_of_inverse_ideal [IsProper y] {J : Y.IdealSheafData}
    (hJ : J.IsInvertible) {r : ℕ} (fin : IsFinite (J.subschemeι ≫ y))
    (rank : ∀ q : Spec (.of k), (J.subschemeι ≫ y).finrank q = r)
    {L M : Y.Modules} (hL : Modules.IsInvertible L) (e : M ≅ L ⊗ J.invModule) :
    V.eulerNumber y M = V.eulerNumber y L + r :=
  (V.eulerNumber_iso y e).trans
    (hJ.eulerChar_sectionsOf_tensor_invModule_eq y fin rank L hL V)

end Scheme.TwoAffineOpenCover

theorem RelEffCartierDiv.eulerChar_tensor_lineBundle_eq
    {k : Type u} [Field k] {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension
      1 f]
    (x : Spec (CommRingCat.of k) ⟶ S) {r : ℕ} (D : RelEffCartierDiv f r x)
    (L : (pullback f x).Modules) (hL : Scheme.Modules.IsInvertible L)
    (𝒱 : (pullback f x).TwoAffineOpenCover) :
    (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (L ⊗ D.lineBundle)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (L ⊗ D.lineBundle)).H1
      = (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) L).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) L).H1 + r :=
  𝒱.eulerNumber_of_inverse_ideal (pullback.snd f x) D.isInvertible_I D.isFinite D.finrank_eq hL
    (Iso.refl (L ⊗ D.lineBundle))

end AlgebraicGeometry
