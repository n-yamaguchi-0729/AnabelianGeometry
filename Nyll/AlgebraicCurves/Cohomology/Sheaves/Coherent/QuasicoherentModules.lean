/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentAffineLocalization
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial

/-! # Quasicoherence on affine charts of a locally trivial sheaf -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

open Scheme.Modules (toOModulePresheaf)

theorem isQuasicoherent_ofModules_of_locallyTrivial
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (M : V.Modules)
    (htriv : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit
        U.toScheme.ringCatSheaf)) :
    (toOModulePresheaf π M).IsQuasicoherent := by
  let := M.isQuasicoherent_of_locallyTrivial htriv
  exact Scheme.Modules.toOModulePresheaf_isQuasicoherent π M

end AlgebraicGeometry.OModulePresheaf
