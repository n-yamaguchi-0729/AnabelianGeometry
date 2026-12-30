/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition

/-! # The presheaf underlying a pointed Picard condition -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 (Spec (.of R))) c)

/-- Subpresheaf of relative Picard classes satisfying the given condition. -/
def relSubPicPresheaf (P : SubPicCondition c ε) : (Over (Spec (.of R)))ᵒᵖ ⥤ Type (u + 1) :=
  P.family.toFunctor

variable {c ε}

@[simp] theorem relSubPicPresheaf_map_coe {P : SubPicCondition c ε}
    {X Y : (Over (Spec (.of R)))ᵒᵖ} (φ : X ⟶ Y) (x : (relSubPicPresheaf c ε P).obj X) :
    ((relSubPicPresheaf c ε P).map φ x).val =
      RigidifiedLineBundle.classesMap ⟨φ.unop.left, Over.w φ.unop⟩ x.val := rfl

end AlgebraicGeometry.RelPicard

end
