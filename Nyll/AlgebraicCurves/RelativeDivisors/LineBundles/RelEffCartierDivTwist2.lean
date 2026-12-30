/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint

/-! # Rigidifying the difference of two divisor modules -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  NeronModelInfra

universe u

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))

theorem RelPicard.rigSection_eq_graphOver {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    RelPicard.rigSection c t ε = graphOver c (t ≫ ε.val)
      (by rw [Category.assoc, ε.property, Category.comp_id]) := rfl

namespace RelEffCartierDiv

variable (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) {r : ℕ} {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} (D : RelEffCartierDiv c r t)

/-- Rigidify the line bundle of the divisor after tensoring by a compensating ideal. -/
noncomputable def rigidifiedDifference (J : (pullback c t).IdealSheafData) :
  (pullback c t).Modules :=
  Scheme.Modules.rigidify (RelPicard.rigSection c t ε) (pullback.snd c t) (D.lineBundle ⊗ J.module)

/-- Subtract the marked point with multiplicity equal to the degree. -/
noncomputable def twistModule : (pullback c t).Modules :=
  D.rigidifiedDifference c ε (RelPicard.sectionIdeal c ε t ^ r)

theorem twistModule_def :
    D.twistModule c ε = Scheme.Modules.rigidify (RelPicard.rigSection c t ε) (pullback.snd c t)
      (D.lineBundle ⊗ ((RelPicard.sectionIdeal c ε t) ^ r).module) := rfl

end RelEffCartierDiv

end AlgebraicGeometry
