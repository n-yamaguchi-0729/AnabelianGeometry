/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist

/-! # Picard and theta bundles -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (ε : SchemeHomOver (𝟙 _) c) {T : Scheme.{u}} (t : T ⟶ Spec (.of R))

section

variable (M : RigidifiedLineBundle c ε t)

/-- Functoriality in the coefficients comes from tensoring before direct image. -/
def picardTransform : (pullback c t).Modules ⥤ T.Modules :=
  tensorLeft M.L ⋙ Scheme.Modules.pushforward (pullback.snd c t)

/-- Picard bundle associated with the family. -/
def picardBundle (N : (pullback c t).Modules) : T.Modules :=
  (picardTransform c ε t M).obj N

/-- Theta bundle associated with the family. -/
def thetaBundle (r n : ℕ) : T.Modules :=
  let twist := sectionTwist c ε t r
  let determinant := Scheme.Modules.det n ((picardTransform c ε t M).obj twist)
  Scheme.Modules.tensorDual determinant

end

@[simp] theorem picardBundle_def (M : RigidifiedLineBundle c ε t) (N : (pullback c t).Modules) :
    picardBundle c ε t M N = (Scheme.Modules.pushforward (pullback.snd c t)).obj (M.L ⊗ N) := rfl

@[simp] theorem thetaBundle_def (M : RigidifiedLineBundle c ε t) (r n : ℕ) :
    thetaBundle c ε t M r n =
      Scheme.Modules.tensorDual (Scheme.Modules.det n
        (picardBundle c ε t M (sectionTwist c ε t r))) := rfl

end AlgebraicGeometry.RelPicard

end
