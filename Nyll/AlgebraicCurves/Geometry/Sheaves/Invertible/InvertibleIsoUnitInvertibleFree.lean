/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildeLocalization
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.InvertibleModules

/-! # Global sections of line bundles on a spectrum -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open Opposite

variable {R : Type u} [CommRing R]

theorem IsInvertible.trivial_of_free_sections
    {L : (Spec (CommRingCat.of R)).Modules} (line : IsInvertible L)
    (free : let P := ((modulesSpecToSheaf (R := CommRingCat.of R)).obj L).presheaf.obj (op ⊤)
      Module.Invertible R P → Module.Free R P) :
    Nonempty (L ≅ 𝟙_ (Spec (CommRingCat.of R)).Modules) := by
  let X := Spec (CommRingCat.of R)
  let P : ModuleCat.{u} R :=
    ((modulesSpecToSheaf (R := CommRingCat.of R)).obj L).presheaf.obj (op ⊤)
  have inv : Module.Invertible Γ(X, ⊤) Γ(L, ⊤) :=
    invertible_affine_sections line ⟨⊤, isAffineOpen_top X⟩
  have invP : Module.Invertible R P :=
    @Module.Invertible.of_ringEquiv R Γ(X, ⊤) _ _
      (StructureSheaf.globalSectionsIso R).commRingCatIsoToRingEquiv
      P _ (show Module Γ(X, ⊤) Γ(L, ⊤) from inferInstance) inv
      (inferInstanceAs (Module R P)) (fun _ _ => rfl)
  obtain ⟨basis⟩ := (Module.Invertible.free_iff_linearEquiv (R := R) (M := P)).mp (free invP)
  have : IsIso (fromTildeΓ (R := CommRingCat.of R) L) :=
    isIso_fromTildeGamma_of_locallyTrivial (R := CommRingCat.of R) L line.exists_trivialization
  let trivial : P ≅ ModuleCat.of R R := basis.toModuleIso
  exact ⟨(asIso (fromTildeΓ (R := CommRingCat.of R) L)).symm ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso trivial ≪≫ tildeSelf (R := CommRingCat.of R) ≪≫
      eqToIso (tensorUnit_eq (X := X)).symm⟩

theorem IsInvertible.nonempty_iso_unit_of_forall_invertible_free (R : Type u) [CommRing R]
    (hPic : ∀ (N : Type u) [AddCommGroup N] [Module R N], Module.Invertible R N → Module.Free R N)
    (L : (Spec (CommRingCat.of R)).Modules) (hL : IsInvertible L) :
    Nonempty (L ≅ 𝟙_ (Spec (CommRingCat.of R)).Modules) :=
  hL.trivial_of_free_sections (hPic _)

end AlgebraicGeometry.Scheme.Modules
