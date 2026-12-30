/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalProperties.Submodule
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
import Nyll.SchemeTheory.Modules.Tensor.AffineTensorSections

/-!
# Tensor sections of quasicoherent modules on affine opens

The Čech localization conditions give native quasicoherence, so the tensor
comparison is the canonical affine tensor-sections map.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

namespace AlgebraicGeometry.Scheme.Modules

theorem bijective_lift_tensorSectionsBilin_of_isQuasicoherent
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) {L M : X.Modules}
    (hL : (toOModulePresheaf π L).IsQuasicoherent) (hM : (toOModulePresheaf π
      M).IsQuasicoherent)
    (U : X.affineOpens) :
    Function.Bijective (TensorProduct.lift (Scheme.Modules.tensorSectionsBilin L M U) :
      Γ(L, U) ⊗[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(L ⊗ M, U)) := by
  let := isQuasicoherent_of_toOModulePresheaf π L hL
  let := isQuasicoherent_of_toOModulePresheaf π M hM
  exact tensorSectionsMap_bijective L M U.val U.property

end AlgebraicGeometry.Scheme.Modules
