/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.AffineTensorSections
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OModulePresheafTensor

/-! # The natural tensor-section comparison on all opens -/

@[expose] public noncomputable section

universe u

open CategoryTheory
open AlgebraicGeometry.Scheme.Modules
  (toOModulePresheaf tensorSectionsMap tensorSectionsMap_restriction)

namespace AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

namespace TensorComparison

open MonoidalCategory

variable (π : V ⟶ Spec (.of R)) (M N : V.Modules)

/-- The native comparison is defined even outside the affine basis. -/
def comparison : Hom ((toOModulePresheaf π M).twist N) (toOModulePresheaf π (M ⊗ N)) where
  app U :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let f : ((toOModulePresheaf π M).twist N).obj U →ₗ[Γ(V, U)]
        (toOModulePresheaf π (M ⊗ N)).obj U := tensorSectionsMap M N U
    f.restrictScalars R
  app_smul U := (tensorSectionsMap M N U).map_smul
  naturality h := LinearMap.ext fun t => tensorSectionsMap_restriction M N (homOfLE h) t

end TensorComparison

end AlgebraicGeometry.OModulePresheaf
