/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts

/-! # The universal presentation pulled back to a scheme -/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_projPresentation_toProj_eq_and_locallyTrivial
    {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}}
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) :
    ∃ (L : X.Modules) (P : L.ProjPresentation (φ ≫ π A n) n), P.toProj = φ ∧
      ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit
          U.toScheme.ringCatSheaf) :=
  ⟨_, (twistingSheafPresentation A n).pullAlong φ, Category.comp_id φ,
    (Scheme.Modules.IsInvertible.pullback φ (isInvertible_twistingSheaf A n)).exists_trivialization⟩

end AlgebraicGeometry.ProjSpace
