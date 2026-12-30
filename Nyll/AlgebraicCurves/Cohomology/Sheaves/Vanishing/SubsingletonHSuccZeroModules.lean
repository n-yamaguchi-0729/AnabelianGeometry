/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesOrderEmbedding
import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentModules

/-!
# Vanishing of first Čech cohomology for another affine cover

The comparison of ordered affine covers transports the vanishing of first
Čech cohomology for a locally trivial module.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

universe u

namespace AlgebraicGeometry.OModulePresheaf

/-- Vanishing for one affine cover implies vanishing for another. -/
theorem subsingleton_HSucc_zero_ofModules_of_subsingleton
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) [IsSeparated π] (M :
      X.Modules)
    (htriv : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj M ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (K K' : X.OrderedAffineCover) (h : Subsingleton ((toOModulePresheaf π M).HSucc K 0)) :
    Subsingleton ((toOModulePresheaf π M).HSucc K' 0) := by
  have hqc := isQuasicoherent_ofModules_of_locallyTrivial π M htriv
  obtain ⟨e⟩ :=
    (nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated π M hqc K' K).2 0
  exact ⟨fun x y => e.injective (h.elim (e x) (e y))⟩

end AlgebraicGeometry.OModulePresheaf
