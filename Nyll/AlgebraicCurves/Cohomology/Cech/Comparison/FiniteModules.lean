/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.CoherentModules
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentModules
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteProper
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf

/-! # Finiteness over a proper scheme from sheaf properties -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

open Scheme.Modules (toOModulePresheaf)

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}}
  (π : V ⟶ Spec (.of R)) [IsProper π] (M : V.Modules)

theorem cechFinite_ofModules_of_finiteType [M.IsQuasicoherent] [M.IsFiniteType]
    (K : V.OrderedAffineCover) : (toOModulePresheaf π M).CechFinite K :=
  (toOModulePresheaf π M).cechFinite_of_isProper
    (Scheme.Modules.toOModulePresheaf_isCoherent π M)
    (Scheme.Modules.toOModulePresheaf_isQuasicoherent π M) K

theorem cechFinite_ofModules_of_locallyTrivial
    (htriv : ∀ x : V, ∃ U : V.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (K : V.OrderedAffineCover) : (toOModulePresheaf π M).CechFinite K := by
  let := M.isQuasicoherent_of_locallyTrivial htriv
  have := isFiniteType_of_local_units M htriv
  exact cechFinite_ofModules_of_finiteType π M K

end AlgebraicGeometry.OModulePresheaf
