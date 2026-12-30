/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildePullback
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildeLocalization
public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.SquareZeroProjectiveModules

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleIsoUnitInvertibleFree

/-! # Lifting a free model across a square-zero quotient -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open TensorProduct

private theorem liftTildeIso {B : Type u} [CommRing B] (I : Ideal B) (sq : I ^ 2 = ⊥)
    (P Q : ModuleCat.{u} B) [Module.Projective B P] [Module.Finite B P]
    [Module.Projective B Q] [Module.Finite B Q]
    (e : let F := pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
         F.obj (tilde P) ≅ F.obj (tilde Q)) : Nonempty (P ≃ₗ[B] Q) := by
  let f := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let model := (tilde.pullbackSpecIso f P).symm ≪≫ e ≪≫ tilde.pullbackSpecIso f Q
  let reduced := (tilde.fullyFaithfulFunctor (R := CommRingCat.of (B ⧸ I))).preimageIso model
  exact Module.Projective.nonempty_linearEquiv_of_baseChange_quotient_of_squareZero
    I sq P Q reduced.toLinearEquiv

theorem IsInvertible.nonempty_iso_unit_of_pullback_squareZero
    {B : Type u} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (L : (Spec (CommRingCat.of B)).Modules) (hL : Scheme.Modules.IsInvertible L)
    (h : Nonempty ((Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj L
          ≅ SheafOfModules.unit (Spec (CommRingCat.of (B ⧸ I))).ringCatSheaf)) :
    Nonempty (L ≅ SheafOfModules.unit (Spec (CommRingCat.of B)).ringCatSheaf) := by
  let P := (moduleSpecΓFunctor (R := CommRingCat.of B)).obj L
  have cmp : IsIso (fromTildeΓ (R := CommRingCat.of B) L) :=
    isIso_fromTildeGamma_of_locallyTrivial (R := CommRingCat.of B) L hL.exists_trivialization
  let model : tilde P ≅ L := @asIso _ _ _ _ _ cmp
  let f := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  obtain ⟨trivial⟩ := h
  rw [← tensorUnit_eq (X := Spec (CommRingCat.of B))]
  apply hL.trivial_of_free_sections
  change Module.Invertible B P → Module.Free B P
  intro line
  apply (Module.Invertible.free_iff_linearEquiv (R := B) (M := P)).mpr
  exact liftTildeIso I hI P (ModuleCat.of B B)
    ((Scheme.Modules.pullback f).mapIso model ≪≫ trivial ≪≫ (pullbackUnitIso f).symm ≪≫
      (Scheme.Modules.pullback f).mapIso (tildeSelf (R := CommRingCat.of B)).symm)

end AlgebraicGeometry.Scheme.Modules
