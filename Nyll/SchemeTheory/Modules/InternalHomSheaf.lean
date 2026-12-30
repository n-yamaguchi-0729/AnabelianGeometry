/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Mathlib.CategoryTheory.Monoidal.Limits.HasLimits
public import Mathlib.CategoryTheory.Sites.Subsheaf

/-! # Descent of arrow-indexed linear maps -/

@[expose] public section

open CategoryTheory

universe u

namespace PresheafOfModules

theorem isSheaf_ihomObj {C : Type u} [Category.{u} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{u}} (F N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    {J : GrothendieckTopology C} (hN : Presheaf.IsSheaf J N.presheaf) :
    Presheaf.IsSheaf J (ihomObj F N).presheaf :=
  (Presheaf.isSheaf_of_iso_iff
    ((toPresheaf _).mapIso (InternalHom.IsSheafAux.sliceIso F N))).mpr (isSheaf_ihom F N hN)

end PresheafOfModules
