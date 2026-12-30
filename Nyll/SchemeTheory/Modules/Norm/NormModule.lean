/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify

/-! # Determinant norm

Normalize a functor on module sheaves by tensoring with the dual of
its value at the unit. Applying this to the exterior power of direct
image gives the norm, including its comparisons and evaluation.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Transport an isomorphism through duality. -/
def dualCongr {A B : Y.Modules} (e : A ≅ B) : tensorDual A ≅ tensorDual B :=
  dualMapIso e

/-- Normalize a functor by tensoring with the dual of its value at the unit. -/
def normalizeAtUnit (F : X.Modules ⥤ Y.Modules) : X.Modules ⥤ Y.Modules :=
  F ⋙ tensorRight (tensorDual (F.obj (𝟙_ X.Modules)))

/-- Transport a natural isomorphism through normalization. -/
def normalizeAtUnitIso {F G : X.Modules ⥤ Y.Modules} (e : F ≅ G) (L : X.Modules) :
    (normalizeAtUnit F).obj L ≅ (normalizeAtUnit G).obj L :=
  e.app L ⊗ᵢ dualCongr (e.app (𝟙_ X.Modules))

/-- Evaluate the normalized functor on the unit. -/
def normalizeAtUnitEval (F : X.Modules ⥤ Y.Modules) :
    (normalizeAtUnit F).obj (𝟙_ X.Modules) ⟶ 𝟙_ Y.Modules :=
  (ihom.ev (F.obj (𝟙_ X.Modules))).app _

/-- The norm functor obtained by normalizing the exterior power of direct image. -/
def normModuleFunctor (π : X ⟶ Y) (d : ℕ) : X.Modules ⥤ Y.Modules :=
  normalizeAtUnit (pushforward π ⋙ sheafifiedExteriorPower Y d)

/-- The norm of a module in the given degree. -/
def normModule (π : X ⟶ Y) (d : ℕ) (L : X.Modules) : Y.Modules :=
  (normModuleFunctor π d).obj L

theorem normModule_def (π : X ⟶ Y) (d : ℕ) (L : X.Modules) :
    normModule π d L = det d ((pushforward π).obj L) ⊗ tensorDual (det d ((pushforward π).obj (𝟙_
      X.Modules))) := rfl

@[simp] theorem normModuleFunctor_obj (π : X ⟶ Y) (d : ℕ) (L : X.Modules) :
    (normModuleFunctor π d).obj L = normModule π d L := rfl

/-- The isomorphism on norms induced by an isomorphism of modules. -/
def normModuleMapIso (π : X ⟶ Y) (d : ℕ) {L L' : X.Modules} (e : L ≅ L') :
    normModule π d L ≅ normModule π d L' :=
  (normModuleFunctor π d).mapIso e

/-- The identity comparison for the norm functor. -/
def normModuleIdIso (d : ℕ) (L : X.Modules) :
    normModule (𝟙 X) d L ≅ det d L ⊗ tensorDual (det d (𝟙_ X.Modules)) :=
  normalizeAtUnitIso (Functor.isoWhiskerRight (pushforwardId X) (sheafifiedExteriorPower X d)) L

/-- Transport norms along the comparison of direct images. -/
def normModuleCongr {π π' : X ⟶ Y} (h : π = π') (d : ℕ) (L : X.Modules) :
    normModule π d L ≅ normModule π' d L :=
  normalizeAtUnitIso (Functor.isoWhiskerRight (pushforwardCongr h) (sheafifiedExteriorPower Y d)) L

theorem normModule_tensorUnit (π : X ⟶ Y) (d : ℕ) :
    normModule π d (𝟙_ X.Modules) =
      det d ((pushforward π).obj (𝟙_ X.Modules)) ⊗ tensorDual (det d ((pushforward π).obj (𝟙_
        X.Modules))) :=
  normModule_def π d _

/-- Evaluation of the norm of the unit. -/
def normModuleUnitEval (π : X ⟶ Y) (d : ℕ) : normModule π d (𝟙_ X.Modules) ⟶ 𝟙_ Y.Modules :=
  normalizeAtUnitEval (pushforward π ⋙ sheafifiedExteriorPower Y d)

end AlgebraicGeometry.Scheme.Modules
