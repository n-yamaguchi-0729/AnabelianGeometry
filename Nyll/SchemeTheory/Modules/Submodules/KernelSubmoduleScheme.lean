/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Cohomology.InjectiveQcoh.IdealPowerQuasicoherent
public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal

/-! # Compatibility of the Stacks kernel comparison with the kernel inclusion -/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

/-- The comparison sends each section to its underlying section in the ambient module. -/
theorem kernelSubmoduleIso_hom_ι {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    (kernelSubmoduleIso φ).hom ≫ kernel.ι φ =
      (show (show X.Modules from (kernelSubmodule φ).toSheafOfModules) ⟶ M from
        (kernelSubmodule φ).ι) := by
  exact kernel.lift_ι φ _ _

end AlgebraicGeometry.Scheme.Modules
