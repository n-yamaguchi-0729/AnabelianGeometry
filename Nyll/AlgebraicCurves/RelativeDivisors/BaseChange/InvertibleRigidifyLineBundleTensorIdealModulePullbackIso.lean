/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRigidify
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2

/-! # Rigidified differences on a smooth open -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  NeronModelInfra

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Normalize an invertible difference using the section of the second projection. -/
theorem invertible_rigidifiedDifference
    {R : Type u} [CommRing R] {C T : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {t : T ⟶ Spec (CommRingCat.of R)} {r : ℕ} (D : RelEffCartierDiv c r t)
    (hd : D.I.IsInvertible) (J : (pullback c t).IdealSheafData) (hj : J.IsInvertible) :
    Scheme.Modules.IsInvertible (D.rigidifiedDifference c ε J) ∧
      Nonempty ((Scheme.Modules.pullback (RelPicard.rigSection c t ε)).obj
        (D.rigidifiedDifference c ε J) ≅ 𝟙_ T.Modules) := by
  have sectionEq : RelPicard.rigSection c t ε ≫ pullback.snd c t = 𝟙 T :=
    pullback.lift_snd _ _ _
  exact Scheme.Modules.IsInvertible.rigidify sectionEq
    (hd.isInvertible_invModule.tensor hj.isInvertible_module)

theorem isInvertible_rigidify_lineBundle_tensor_idealModule_and_nonempty_pullback_iso_of_supportedIn
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {ρ : ℕ} (E : RelEffCartierDiv c ρ (𝟙 (Spec (CommRingCat.of R)))) (hEU : E.SupportedIn U)
    {r : ℕ} {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (D : RelEffCartierDiv c r t)
    (hD : D.SupportedIn U) :
    Scheme.Modules.IsInvertible
        (Scheme.Modules.rigidify (RelPicard.rigSection c t ε) (pullback.snd c t)
          (D.lineBundle ⊗ (E.pullbackAlong t (Category.comp_id t)).idealModule)) ∧
      Nonempty ((Scheme.Modules.pullback (RelPicard.rigSection c t ε)).obj
          (Scheme.Modules.rigidify (RelPicard.rigSection c t ε) (pullback.snd c t)
            (D.lineBundle ⊗ (E.pullbackAlong t (Category.comp_id t)).idealModule)) ≅ 𝟙_ T.Modules)
              := by
  exact invertible_rigidifiedDifference c ε D (isInvertible_I_of_supportedIn U D hD)
    (E.pullbackAlong t (Category.comp_id t)).I
    (isInvertible_I_of_supportedIn U _ (hEU.pullbackAlong t (Category.comp_id t)))

end AlgebraicGeometry.RelEffCartierDiv
