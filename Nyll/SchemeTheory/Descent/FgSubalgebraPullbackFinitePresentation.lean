/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Adjoin.FG
import Nyll.SchemeTheory.Descent.SubalgebraStagesIsLimitCone
import StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.Glueing

/-!
# Finitely presented schemes descend to finitely generated coefficient rings

Apply Stacks 01ZM to the inverse limit of the spectra of subalgebras
containing the prescribed finite set of coefficients.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

open SubalgebraStages

/-- A finitely presented scheme over an affine base has a model over a finitely
generated subalgebra containing any prescribed finite set of coefficients. -/
theorem exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) [QuasiCompact g] [QuasiSeparated g]
    [LocallyOfFinitePresentation g] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
        IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by
  let S := finsetStages (A₀ := A₀) s
  let D := specDiagram S
  let c := specCone S
  let hc := SubalgebraStages.spectrumLimit S (mem_some_finsetStages s)
  have : ∀ {i j : (Finset A)ᵒᵖ} (h : i ⟶ j), IsAffineHom (D.map h) :=
    fun h => inferInstanceAs (IsAffineHom (specTrans S h.unop.le))
  have : ∀ i, CompactSpace (D.obj i) :=
    fun i => inferInstanceAs (CompactSpace (Spec (CommRingCat.of ↥(S i.unop))))
  have : ∀ i, QuasiSeparatedSpace (D.obj i) :=
    fun i => inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of ↥(S i.unop))))
  have hg : FinitePresentation g := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨i, X₀, f₀, π, hp, hpb⟩ := LimitDescent.exists_isPullback_of_finitePresentation D c hc g hg
  exact ⟨S i.unop, fg_finsetStages s i.unop, subset_finsetStages s i.unop,
    X₀, f₀, π, hp.1, hp.2.1, hp.2.2, hpb⟩

end AlgebraicGeometry
