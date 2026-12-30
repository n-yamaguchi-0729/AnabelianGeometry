/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Descent.ToDescentDataMapBijective
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.ToDescentDataMapBijectiveUnit

/-! # Descent of morphisms between invertible sheaves -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Bicategory

namespace AlgebraicGeometry.Scheme.Modules

namespace IsInvertible

theorem toDescentData_map_bijective_of_isAffineHom_of_flat_of_surjective
    {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) [IsAffineHom q] [Flat q] [Surjective q]
    (L₁ L₂ : Y.Modules) (h₁ : Scheme.Modules.IsInvertible L₁) (h₂ : Scheme.Modules.IsInvertible L₂)
      :
    Function.Bijective
      ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
        (fun _ : Unit => q)).map : (L₁ ⟶ L₂) → _) := by
  have : L₁.IsQuasicoherent := L₁.isQuasicoherent_of_locallyTrivial h₁.exists_trivialization
  have : L₂.IsQuasicoherent := L₂.isQuasicoherent_of_locallyTrivial h₂.exists_trivialization
  exact bijective_descentHom_of_quasicoherent q L₁ L₂

end IsInvertible

end AlgebraicGeometry.Scheme.Modules
