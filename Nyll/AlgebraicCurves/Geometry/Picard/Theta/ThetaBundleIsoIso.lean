/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle

import Mathlib.CategoryTheory.Products.Basic

/-!
Functoriality of the theta bundle under an isomorphism of the underlying line bundles.
-/

@[expose] public section

namespace AlgebraicGeometry.RelPicard

open CategoryTheory CategoryTheory.Limits MonoidalCategory NeronModelInfra

universe u

theorem nonempty_thetaBundle_iso_of_iso
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) {T : Scheme.{u}} (t : T ⟶ Spec
      (CommRingCat.of R))
    (M M' : RigidifiedLineBundle c ε t) (e : M.L ≅ M'.L) (r n : ℕ) :
    Nonempty (thetaBundle c ε t M r n ≅ thetaBundle c ε t M' r n) := by
  let F : (pullback c t).Modules ⥤ T.Modules :=
    tensorRight (sectionTwist c ε t r) ⋙ Scheme.Modules.pushforward (pullback.snd c t) ⋙
      Scheme.Modules.sheafifiedExteriorPower T n
  let D : T.Modulesᵒᵖ ⥤ T.Modules :=
    MonoidalClosed.internalHom ⋙ (evaluation T.Modules T.Modules).obj (𝟙_ T.Modules)
  change Nonempty (D.obj (Opposite.op (F.obj M.L)) ≅ D.obj (Opposite.op (F.obj M'.L)))
  exact ⟨D.mapIso (F.mapIso e).symm.op⟩

end AlgebraicGeometry.RelPicard
