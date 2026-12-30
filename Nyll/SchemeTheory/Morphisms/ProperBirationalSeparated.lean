/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Restrict
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.AwayRatio
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.NagataCompactification.Basic
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Variety

/-!
# Compactifications over an affine base

Nagata compactification (Stacks Tag 0F41) leaves the source unchanged.
For an integral source, replacing the ambient space by the scheme-theoretic
image gives an integral compactification, still open over the entire source.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A separated finite-type morphism admits the requested factorization with
the identity as the proper surjection. -/
theorem exists_isProper_surjective_isOpenImmersion_comp_eq_of_isSeparated
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f := by
  obtain ⟨c, _⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f
  exact ⟨X, c.space, 𝟙 X, c.immersion, c.toBase, inferInstance, inferInstance,
    inferInstance, inferInstance, c.immersion_toBase.trans (Category.id_comp f).symm⟩

/-- The integral case needs no additional modification of the source. -/
theorem exists_isProper_surjective_isOpenImmersion_comp_eq_of_isIntegral
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f :=
  exists_isProper_surjective_isOpenImmersion_comp_eq_of_isSeparated f

/-- The integral compactification is an isomorphism on the full source
under the identity modification. -/
theorem exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f ∧
      IsIntegral X' ∧ IsIntegral P ∧ ∃ U : X.Opens, U ≠ ⊥ ∧ IsIso (π ∣_ U) := by
  obtain ⟨c, hqc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f
  have : IsIntegral (Over.mk f).left := inferInstanceAs (IsIntegral X)
  refine ⟨X, c.immersion.image, 𝟙 X, c.immersion.toImage, c.immersion.imageι ≫ c.toBase,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, inferInstance,
    c.immersion.isIntegral_image, ⊤, top_ne_bot, ?_⟩
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι, c.immersion_toBase, Category.id_comp]
  · exact (isPullback_morphismRestrict (𝟙 X) ⊤).isIso_fst_of_isIso

end AlgebraicGeometry
